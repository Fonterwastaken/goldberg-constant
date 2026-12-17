# R102 — actual G8 negative moment and a direct finite projection

Status: classical analytic identities established below; accompanying Lean source is a candidate, not kernel accepted. No claim of unconditional A2=mu.

## 1. Actual factorization and the first negative moment

Let c be an actual Configuration enclosing r=51/2000, R=sqrt(r), and let a_i list its zeros with their actual positive multiplicities (normalizedZeroIndex). Write m=zeroMass, alpha_i=a_i/R. By the actual finite factorization theorem,

f(R z)=R^m H(R z) product_i(z-alpha_i),

where H is holomorphic and zero-free in the original unit disk. Each |alpha_i|<=R<1. Take a holomorphic logarithm G of H, and take B(x)=log(1-x) on |x|<1 with B(0)=0. Thus B'(0)=-1. On the central circle define

L(z)=G(R z), N(v)=m log R+sum_i B(alpha_i v).

Both are holomorphic on a neighborhood of the closed unit disk. On |z|=1 the exponential of L(z)+N(z^-1) equals f(R z)/z^m. The actual periodic strip logarithm J delivered by the source winding theorem exponentiates to exactly this same function on the annulus. Its difference from L+N(inverse) is a constant in 2 pi i Z, since both are holomorphic on the connected strip, have the same exponential, and the difference takes values in a discrete set. Absorb that constant in N. This yields the actual boundary log g(z)=L(z)+N(z^-1) and Re g(z)=log|f(R z)|. In particular

N'(0)=-sum_i alpha_i.

The normalized first negative Laurent coefficient g_-1 equals the normalized circle average of z g(z). To see this without an infinite Fourier series, invert the circle and apply the already checked Cauchy derivative projector R90 at w=0 and scale 1, with the two holomorphic factors swapped. The kernel is 1/z on the circle. Therefore

g_-1 = N'(0) = -sum_i alpha_i,  |g_-1| <= m R.

This attaches the moment to the same actual f and its marked multiplicities, not a separately supplied sequence. The constant phase of the logarithm has no effect on g_-1.

## 2. Jensen upper bound in terms of a single boundary functional

Let beta=b/R for an actual one-point b, so |beta|<=R. By the holomorphic Poisson formula for L and N, using z^-1=conj z on the unit circle,

Jensen(beta)=Re(L(beta)+N(conj beta)).

Also R90 positive and negative Cauchy projections give

C_beta(g)=average z/(z-beta) g(z)=L(beta)+N(0).

For any complex c1 define

T_beta,c1(g)=average [z/(z-beta)-c1 z] g(z).

Thus Jensen(beta)=Re[T_beta,c1(g)+c1 g_-1+N(conj beta)-N(0)].

For the actual finite factorization, N(conj beta)-N(0)=sum_i B(alpha_i conj beta). Each product has modulus <=r, so

Re(N(conj beta)-N(0)) <= m log(1+r)
 <= m r <= m[r+r^2/(2(1-r))].

The first inequality uses Re B(x)=log|1-x| and |1-x|<=1+|x|. In fact this is slightly sharper than the old absolute negative-series tail estimate and needs no infinite sum or sign assumption. Hence

Jensen(beta) <= Re T_beta,c1(g)+m R|c1|+m r.

For G8 choose c1=(A_1/3)exp(2 pi i c), where c is the complex mean of the source map. The phase need not be real; the cancellation uses exactly the same c1 in both the polynomial and the actual moment.

## 3. Exact L2 norm of the single error kernel

Write k(z)=z/(z-beta) on the unit circle. Its norm squared is poissonKernel(0,beta,z)/(1-|beta|^2), so its normalized average equals 1/(1-|beta|^2). The cross term with z vanishes:

average k(z) conj(z) = average 1/(z-beta)
 = average z/(1-beta z)=0,

where the second equality uses inversion of the circle, and the third is the mean-value formula for a holomorphic function on a neighborhood of the closed unit disk. Consequently

average |k(z)-c1 z|^2 = 1/(1-|beta|^2)+|c1|^2.

For any continuous error e with |e|<=eta, Cauchy–Schwarz against normalized circle measure gives

|T_beta,c1(e)| <= eta sqrt(1/(1-|beta|^2)+|c1|^2).

This is exactly the joint error factor already used by the R74 G8 arithmetic. It replaces the infinite weighted Fourier/Bessel passage by an elementary direct kernel identity.

## 4. Finite polynomial and original G8 arithmetic

For a finite Laurent polynomial P=sum_j p_j z^j, the Cauchy formula and inversion show
T_beta,c1(P)=sum_{j>=0} p_j beta^j-c1 p_-1.
All terms are finite. In the actual composition, subtracting c1 p_-1 from p_0 gives the existing signed difference D(n,k)-(A_1/3)D(n-1,k), multiplied by exp(2 pi i n c). This calculation is valid for arbitrary real mean of the lift: the phases have the same factor on the two summands. The zero-mode base is A_0+6 pi i c-A_1 A_-1/3. Its real part is A_0(real)-6 pi Im c-A_1 A_-1/3.

The original R74 cap of 3.488144083914 for G8 used the larger negative contribution 3[r+r^2/(2(1-r))]. Replacing that term by 3r saves exactly 3r^2/(2(1-r)), about 0.001000897. The new conditional cap is therefore less than 3.487144, while the actual Jensen lower bound remains 3.49. This does not depend on improving the 68 point enclosures or replacing any of the original signed cancellation bounds.

Remaining formal work: construct the general log split from actual finite factorization and actual source exponential identity; link the actual target/source Fourier enclosures and the polynomial coefficient identities to this functional; verify the direct kernel bound in Lean or retain the existing Bessel proof; establish actual classification, cutoff, minimizer and variation. The exact numerical check is a comparison of already certified arithmetic, not an unconditional G8 theorem. No external review or final theorem is claimed.
