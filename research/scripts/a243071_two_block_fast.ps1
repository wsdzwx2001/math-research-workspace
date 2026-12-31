param(
    [ValidateRange(3, 100)][int]$MinRank = 3,
    [ValidateRange(3, 100)][int]$MaxRank = 12
)
$ErrorActionPreference = "Stop"
if ($MinRank -gt $MaxRank) { throw "MinRank must not exceed MaxRank." }
Add-Type -TypeDefinition @"
using System;
using System.Numerics;
using System.Collections.Generic;

public static class A243071TwoBlockSearch
{
    private const int Modulus = 30375;
    private struct Pair
    {
        public int Shift;
        public UInt128 Multiplier, Offset;
        public Pair(int shift, UInt128 multiplier, UInt128 offset)
        { Shift = shift; Multiplier = multiplier; Offset = offset; }
    }
    private static int[] primes, twoMod;
    private static UInt128[] two;
    private static Pair[][] buckets;
    private static long prefixes, tested;
    private static List<UInt128> fixedPoints;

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
        if (value >= (BigInteger.One << 126)) throw new ArgumentOutOfRangeException();
        var table = new List<Pair>[Modulus];
        for (int i = 0; i < Modulus; i++) table[i] = new List<Pair>();
        BigInteger power3 = 1;
        int bound = 0;
        while ((root * power3) <= (value << bound))
        {
            if (rank + bound + BitOperations.Log2((uint)primes[rank]) + 1 >= 128)
                throw new ArgumentException("Rank and depth exceed the integer range.");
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
                    var pair = new Pair(bound, (UInt128)mult, ((UInt128)1 << (e + 1)) + 1);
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

    private static void Visit(UInt128 n, UInt128 a, int residue, int limit, int remaining)
    {
        prefixes++;
        if (a == n) { fixedPoints.Add(n); return; }
        if (remaining == 0) return;
        UInt128 baseValue = a - 3;
        foreach (Pair pair in buckets[residue])
        {
            if (pair.Shift > remaining) break;
            tested++;
            UInt128 candidate = (baseValue << pair.Shift) + pair.Offset;
            if (candidate / pair.Multiplier == n && candidate % pair.Multiplier == 0)
                fixedPoints.Add(candidate);
        }
        UInt128 nextValue = (a << 1) + 1;
        int nextResidue = 2 * residue + 1 + Modulus;
        for (int rank = 3; rank <= limit; rank++)
        {
            UInt128 child = n * (uint)primes[rank];
            UInt128 childValue = nextValue - two[rank];
            if (child > childValue) break;
            Visit(child, childValue, (nextResidue - twoMod[rank]) % Modulus, rank, remaining - 1);
        }
    }

    public static IEnumerable<string> Run(int low, int high)
    {
        primes = Primes(high + 1);
        two = new UInt128[high + 1];
        twoMod = new int[high + 1];
        for (int r = 0; r <= high; r++)
        {
            two[r] = (UInt128)1 << r;
            twoMod[r] = r == 0 ? 1 : 2 * twoMod[r - 1] % Modulus;
        }
        for (int rank = low; rank <= high; rank++)
        {
            int bound = Prepare(rank);
            prefixes = tested = 0;
            fixedPoints = new List<UInt128>();
            UInt128 root = (uint)primes[rank], value = (two[rank] << 1) - 1;
            if (root <= value)
                Visit(root, value, (2 * twoMod[rank] + Modulus - 1) % Modulus, rank, bound);
            yield return string.Format("{0}: p={1}, extra={2}, prefixes={3}, tested={4}, fixed=[{5}]",
                rank, root, bound, prefixes, tested, string.Join(", ", fixedPoints));
        }
    }
}
"@
[A243071TwoBlockSearch]::Run($MinRank, $MaxRank)
