# ZP11 的无条件证明

以下证明直接对应官方 冻结命题（需通过平台 CLI 查询）。设 (X) 为充分大的整数，(L=log X)，(T=lfloor3X/2
floor)。所有渐近式均在 (X	oinfty) 时使用。

## 特征和归约

写 (I_N) 为冻结式中的中间区间内与 (N) 互素的整数集。对 (a,bin I_N)，模 (N) 的特征正交性给出

[
rac1{arphi(N)}sum_{chimod N}
 chi(-1),overline{chi(a)},chi(b)
=mathbf 1_{a+b=N}.
]

确实，特征和要求 (aequiv-bmod N)，而 (0<a,b<N)。由于 (I_N) 在 (amapsto N-a) 下不变，故冻结式的 (C_k) 等于 (sum_{ain A} x(a)^k)。素数项 (x(a)=1)。半素数项 (0le x(a)le1/2)，其对 (2C_5-C_4) 的贡献为 (-w(a))，其中 (w(a)=x(a)^4(1-2x(a)))。记 (B(N)=|B|)，(M(N)=sum_{ain Q}w(a))，(G(N)=B(N)-M(N))。

## 第一矩

任何一对不同的奇素数 (p,qin(X/2,X]) 给出一个计入的有序表示 (N=p+q)。它满足 (X<Nle 2X)，两个素数都落在 ([N/4,3N/4])，且 (gcd(p,N)=1)。排除对角线 (p=q) 后，素数定理给出

[
 sum_{substack{X<Nle2X\2mid N}} B(N)
  ge (1/4+o(1))rac{X^2}{L^2}.
]

对 (0le xle 1/2)，有 (x(1-2x)le1/8) 和 (x^2le1/4)，故 (w(a)le x(a)/32)。区间中的半素数可唯一写成 (a=pr)，其中 (p,r) 为素数且 (ple r)，并允许 (p=r)。此时 (age X/4)，所以

[
sum_{substack{X/4le ale T\a	ext{ 为半素数}}} w(a)
le rac{1}{32log(X/4)}
 sum_{plesqrt T}log p,pi(T/p).
]

素数定理对 (T/pgesqrt T) 一致给出 (pi(T/p)le (2+o(1))T/(plog T))。这里可直接使用平台已验收模块 `FixedEvenGoldbachMultipleIntervalUpperSieve` 中的 `FixedEvenIntervalSieve.CentralSelberg.weighted_harmonic)，其结论是 (sum_{ple y}log p/ple 2log y)。因此上式至多为 ((1/16+o(1))T/L)。在所有 (N) 上相加时，每个半素数至多对应 (pi(T)) 个素数 (N-a)，于是

[
sum_{substack{X<Nle2X\2mid N}} M(N)
le (9/64+o(1))rac{X^2}{L^2}.
]

合并得到 (sum G(N)ge aX^2/L^2)，其中可取固定常数 (a=1/16)。

## 第二矩和正密度

令 (R(N)=#{p: p, N-p	ext{ 都是素数}})，于是 (G(N)le B(N)le R(N))。已验收的 `Conjectures.Goldbach.FixedEvenGoldbachMultipleIntervalUpperSieve` 取 (j=1,A=0,H=N) 即给出

[
R(N)le C,rac{N}{(log N)^2}rac{N}{arphi(N)}
]

对充分大的偶数 (N) 成立。令 (h(p)=(p/(p-1))^2-1)，则 (0le h(p)le6/p)。按平方自由因子展开

[
sum_{nle 2X}left(rac{n}{arphi(n)}
ight)^2
=sum_{substack{dle 2X\d	ext{ 平方自由}}}
leftlfloorrac{2X}{d}
ight
floorprod_{pmid d}h(p)
le 2Xexp!left(6sum_{kge2}k^{-2}
ight).
]

故存在固定 (K>0)，使 (sum_{X<Nle2X, 2mid N}R(N)^2le KX^3/L^4)。

取 (E_X={N:X<Nle2X, 2mid N, G(N)ge (a/2)X/L^2})。其补集在第一矩中至多贡献 ((a/2)X^2/L^2)，因为区间中至多 (X) 个整数。因此

[
(a/2)X^2/L^2lesum_{Nin E_X}G(N)
lesum_{Nin E_X}R(N)
le |E_X|^{1/2}sqrt K,X^{3/2}/L^2 .
]

所以 (|E_X|ge a^2X/(4K))。对 (Nin E_X)，有 (G(N)(log N)^2ge aX/2ge aN/4)。取 (c=min(a/4,a^2/(4K))>0)，同时得到冻结式要求的个数下界和逐点强度下界。

这个证明只给出 ZP11 的正密度结论。ZP12 要求所有充分大的偶数逐点满足同一类型的下界。
