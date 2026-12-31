param(
    [ValidateRange(3, 100)][int]$MinRank = 3,
    [ValidateRange(3, 100)][int]$MaxRank = 12,
    [ValidateRange(-1, 100)][int]$RootShard = -1
)
$ErrorActionPreference = "Stop"
if ($MinRank -gt $MaxRank) { throw "MinRank must not exceed MaxRank." }
Add-Type -TypeDefinition @"
using System;
using System.Numerics;
using System.Collections.Generic;

public static class A243071BigIntegerSearch
{
    private const int Modulus = 30375;
    private struct Pair
    {
        public int Shift;
        public BigInteger Multiplier, Offset;
        public Pair(int shift, BigInteger multiplier, BigInteger offset)
        { Shift = shift; Multiplier = multiplier; Offset = offset; }
    }
    private static int[] primes, twoMod;
    private static int rootShard;
    private static BigInteger[] two;
    private static Pair[][] buckets;
    private static long prefixes, tested;
    private static List<BigInteger> fixedPoints;

    private static int[] Primes(int count)
    {
        var primes = new List<int> {2};
        for (int n = 3; primes.Count < count; n += 2)
        {
            bool prime = true;
            foreach (int p in primes)
            {
                if (p * p > n) break;
                if (n % p == 0) { prime = false; break; }
            }
            if (prime) primes.Add(n);
        }
        return primes.ToArray();
    }

    private static int ModPow(int b, int e, int m)
    {
        int result = 1;
        while (e > 0)
        {
            if ((e & 1) != 0) result = result * b % m;
            b = b * b % m;
            e >>= 1;
        }
        return result;
    }

    private static int Prepare(int rank)
    {
        BigInteger root = primes[rank], value = (BigInteger.One << (rank + 1)) - 1;
        var table = new List<Pair>[Modulus];
        for (int i = 0; i < Modulus; i++) table[i] = new List<Pair>();
        BigInteger power3 = 1;
        int bound = 0;
        while ((root * power3) <= (value << bound))
        {
            if (bound != 0)
            {
                BigInteger mult = power3;
                for (int f = 0; f <= bound && root * mult <= (value << bound); f++)
                {
                    int e = bound - f;
                    int m = (int)(BigInteger.Pow(3, Math.Min(e, 5)) * BigInteger.Pow(5, Math.Min(f, 3)));
                    int inv = ModPow((m + 1) / 2, bound, m);
                    int offset = (ModPow(2, e + 1, m) + 1) % m;
                    int residue = (3 + m - (offset * inv % m)) % m;
                    var pair = new Pair(bound, (BigInteger)mult, ((BigInteger)1 << (e + 1)) + 1);
                    for (int i = residue; i < Modulus; i += m) table[i].Add(pair);
                    if (e != 0) mult = mult / 3 * 5;
                }
            }
            power3 *= 3;
            bound++;
        }
        buckets = new Pair[Modulus][];
        for (int i = 0; i < Modulus; i++) buckets[i] = table[i].ToArray();
        return bound - 1;
    }

    private static void Visit(BigInteger n, BigInteger a, int residue, int limit, int remaining, bool isRoot = false)
    {
        if (!isRoot || rootShard <= 0) checked { prefixes++; }
        if (a == n) { if (!isRoot || rootShard <= 0) fixedPoints.Add(n); return; }
        if (remaining == 0) return;
        BigInteger baseValue = a - 3;
        foreach (Pair pair in (isRoot && rootShard > 0 ? Array.Empty<Pair>() : buckets[residue]))
        {
            if (pair.Shift > remaining) break;
            checked { tested++; }
            BigInteger candidate = (baseValue << pair.Shift) + pair.Offset;
            if (candidate / pair.Multiplier == n && candidate % pair.Multiplier == 0)
                fixedPoints.Add(candidate);
        }
        BigInteger nextValue = (a << 1) + 1;
        int nextResidue = 2 * residue + 1 + Modulus;
        for (int rank = 3; rank <= limit; rank++)
        {
            if (isRoot && rootShard >= 0 && rank != rootShard) continue;
            BigInteger childValue = nextValue - two[rank];
            if (n > childValue / (uint)primes[rank]) break;
            BigInteger child = n * (uint)primes[rank];
            Visit(child, childValue, (nextResidue - twoMod[rank]) % Modulus, rank, remaining - 1);
        }
    }

    public static IEnumerable<string> Run(int low, int high, int shard)
    {
        rootShard = shard;
        primes = Primes(high + 1);
        two = new BigInteger[high + 1];
        twoMod = new int[high + 1];
        for (int r = 0; r <= high; r++)
        {
            two[r] = (BigInteger)1 << r;
            twoMod[r] = r == 0 ? 1 : 2 * twoMod[r - 1] % Modulus;
        }
        for (int rank = low; rank <= high; rank++)
        {
            int bound = Prepare(rank);
            prefixes = tested = 0;
            fixedPoints = new List<BigInteger>();
            BigInteger root = (uint)primes[rank], value = (two[rank] << 1) - 1;
            if (root <= value)
                Visit(root, value, (2 * twoMod[rank] + Modulus - 1) % Modulus, rank, bound, true);
            yield return string.Format("{0}: p={1}, extra={2}, prefixes={3}, tested={4}, fixed=[{5}]",
                rank, root, bound, prefixes, tested, string.Join(", ", fixedPoints));
        }
    }
}
"@
[A243071BigIntegerSearch]::Run($MinRank, $MaxRank, $RootShard)
