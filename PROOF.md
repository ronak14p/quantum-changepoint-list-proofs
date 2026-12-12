# Proof record

**Claim 1.** Fix two known unit vectors $a,b$ in a finite dimensional complex Hilbert space, with $r=|\langle a,b\rangle|\in[0,1]$. For $n\ge1$ let label $i\in\{0,\ldots,n-1\}$ prepare
$$u_i=b^{\otimes i}\otimes a^{\otimes(n-1-i)}.$$
There is one copy of this string. A measurement reports at most $k$ labels and must include the true one with probability one for each input. There is no inconclusive option. For each integer $k\ge1$,
$$
\left[\text{for every finite } n \text{ there exists such a joint POVM}\right]
\quad\Longleftrightarrow\quad (k+1)r\le k-1.
$$
In particular for $r<1$ the least uniform list size is $\lceil(1+r)/(1-r)\rceil$. This is also the eventual exact minimum for all sufficiently large $n$. The POVM can depend on $n$. The criterion is not necessary at a given short length.

**Claim 2.** Take $n\ge k+1$. Suppose each effect is positive under partial transposition (PPT) across every cut after an initial segment of the sites. If $e_i$ is the probability of omitting label $i$ from a list of size at most $k$, every consecutive window $W$ of $k+1$ labels satisfies
$$
\sum_{i\in W}e_i\ge\frac{r^{2k}}{k+1},\qquad
\max_{i\in W} e_i\ge\frac{r^{2k}}{(k+1)^2}.
$$
Thus for positive overlap the zero-error minimum in this class is $n$. Fully separable and finite-round LOCC measurements are included. For example, at $r=1/2$ joint measurements always suffice with three labels, while the prefix-PPT worst error for three labels is at least $1/1024$ for every $n\ge4$. Partition into disjoint windows to obtain the uniform-prior lower bound $\lfloor n/(k+1)\rfloor r^{2k}/[n(k+1)]$.

## Dependencies and provenance

The Gram criterion and the mass obstruction are known. See the comparisons in [PRIOR.md](PRIOR.md). The proposed contribution is the matching sparse factorization for every $k$ and the quantitative restriction on prefix-PPT measurements. The elementary qualitative LOCC consequence has a prior route.

* Rephasing and the Gram criterion reduce Claim 1 to real finite amplitudes.
* Slot counts → clipped-gap recurrence → translated sparse rows → thinning → upper bound.
* Sparse Cauchy inequality → exact mass → lower bound, independent of the construction.
* Partial-transpose test → one omitted label per outcome → window inequality. This proof is independent of Claim 1.
* The product refinement proof below gives a second route to the separable zero-error obstruction.

### Gram reduction

Rephase $b$ so the overlap is real nonnegative. This only rephases each string. Counting unequal sites gives $G_{ij}=\langle u_i,u_j\rangle=r^{|i-j|}$ with $0^0=1$. Outcomes may be grouped by reported list, leaving a finite POVM. If $E_o$ is an effect and $i$ is omitted, $E_o^{1/2}u_i=0$ by the squared norm identity. Stack the coordinates of $E_o^{1/2}u_i$ over outcomes. The columns have Gram $G$ by completeness. Splitting each complex coordinate into real and imaginary rows preserves this real Gram and introduces no additional nonzero labels per row.

Conversely suppose real columns $v_i$ have Gram $G$ and every row is supported on at most $k$ labels. View these columns in a complex coordinate space. Sending $u_i$ to $v_i$ defines an isometry $V$ on the span because the norm squared of every linear combination is preserved, including zero combinations. Pull back each coordinate projector by $V$ and report the row support. Effects sum to the identity on the span. Assign its orthogonal complement projector to any valid outcome, dropping empty zero rows. This works also for dependent inputs. Thus a sum of nonnegative multiples of sparse outer products suffices, taking square roots of the weights. This step explains why the incidence vectors below specify an actual measurement.

### The endpoint construction

First let $k\ge2$ and $b_*=(k-1)/(k+1)$. Write $p=b_*$. Start with slots $0,\ldots,k-1$. Pick a cut $c\in\{0,\ldots,k-2\}$ uniformly and insert $h$ holes after $c$. The new positions are $s_x=x+h\,\mathbf 1_{x>c}$. Use the finite distribution
$$
\Pr(H=h)=(1-p)p^h\quad(0\le h<n),\qquad \Pr(H=n)=p^n .
$$
For fixed $c,h$ and each $0\le t<n+k+h$ take the row
$$v_t(i)=\mathbf 1\{i=t-s_x\text{ for some }x\}.$$
Give its outer product weight $\Pr(H=h)/[k(k-1)]$. Repeated or empty rows cause no problem. Each row has at most $k$ nonzeros since the slots are strictly increasing. For $i\le j$ write $d=j-i$. Summing $v_t(i)v_t(j)$ over $t$ counts pairs with $s_x+d=s_y$ exactly once each, via $t=j+s_x=i+s_y$. Every such $t$ is in range, including at the edges of the label interval. Thus no periodic wrapping is used. The reflected orientation gives the same counts as translating $+s_x$.

Sum this pair count over cuts. Before shifting, there are $(k-d)_+$ pairs of distance $d$, each crossed by exactly $d$ cuts when $d<k$. Put
$$B_d=(k-d)_+(k-1-d),\qquad C_d=(k-d)_+d\quad(d\ge0),\qquad C_e=0\ (e<0).$$
Pairs not crossing the cut contribute $B_d$. Crossing pairs contribute $C_{d-h}$. This also works at $h=0$ and $d=0$. Write $F_d=B_d+\mathbb E C_{d-H}$. The tail starting at $n$ contributes zero to the crossing part for $d<n$, while the noncrossing part retains all its probability. For $1\le d<n$, shifting the finite geometric sum by one yields
$$F_d-pF_{d-1}=B_d+(1-p)C_d-p B_{d-1}=0.$$
Indeed for $d\le k$ the right side factors as $(k-d)(k-1-p(k+1))$, and for $d>k$ every term vanishes. Since $F_0=k(k-1)$, the weighted Gram entry is $p^d$. The construction uses at most $(k-1)(n+1)(2n+k)$ rows before merging.

### Smaller overlap and boundaries

For $0\le r\le p$, put $q=r/p$. Independently keep each edge between successive labels with probability $q$. Restrict each endpoint row to each connected run, summing the resulting outer products and averaging. Two labels $d$ apart remain together with probability $q^d$, giving exactly $r^d$. This is a finite convex combination. For a polynomial enumeration, take one row with ordered support $z_1<\cdots<z_m$. A run of support labels $z_a,\ldots,z_b$ has weight multiplier
$$q^{z_b-z_a}(1-q^{z_a-z_{a-1}})(1-q^{z_{b+1}-z_b}),$$
omitting each factor whose neighbor is absent. The two boundary events and the interior event involve disjoint edge sets. This gives at most $k(k+1)/2$ subrows per original row. The same argument with edge-dependent probabilities $r_j/p$ covers varying site overlaps $r_j\le p$ after local rephasing. This extension and the compressed enumeration are written corollaries.

For $r=0$ use singleton rows. For $k=1$ any positive $r$ already fails for two labels. For $r=1$ the strings coincide up to phase and the minimum is $n$. For $n=1$ report the single label.

### Necessity and eventual equality

For a row $w$ of support size at most $k$, $(\sum_i w_i)^2\le k\sum_i w_i^2$. Sum over rows to obtain $S_n=\sum_{ij}G_{ij}\le kn$. Direct summation by diagonals, or differencing consecutive sizes, gives
$$S_n=n+2\sum_{d=1}^{n-1}(n-d)r^d,\qquad
 (1-r)^2 S_n=n(1-r)(1+r)-2r(1-r^n).$$
If $r<1$ and $D=(1+r)-k(1-r)>0$, any integer $n>2r/[(1-r)D]$ violates the required inequality. This proves necessity. For the eventual minimum $K=\lceil(1+r)/(1-r)\rceil>1$, apply the obstruction with $k=K-1$ and the construction with $k=K$. For $K=1$ the singleton argument suffices.

### Restricted measurements and errors

Choose a local basis in which both letters are real, possible by rephasing and orthogonalizing. PPT is independent of local basis by unitary conjugation. In any $k+1$ consecutive labels, the strings vary only on $k$ successive sites. Contract the outside sites against their fixed unit product state. This preserves completeness, positivity and PPT on each prefix of the active sites. Indeed extend that prefix leftwards to a global prefix, then contraction with the fixed real letters commutes with the extra transposes. The empty and full cuts require only ordinary positivity and its full transpose.

Let $X=a^k$ and $Y=b^k$ denote tensor powers on the active sites. For each outcome $o$ choose one omitted window label $f(o)=i$, possible by cardinality. Splice $Y$'s first $i$ sites onto $X$ to get $U_i$, the input at that label, and do the opposite to get $V_i$. Write $P_o(w)=\langle w,E_o w\rangle$ and $z_o=\operatorname{Re}\langle X,E_oY\rangle$. With $\Gamma_i$ the partial transpose on the first $i$ sites,
$$
0\le\langle U_i-tV_i,E_o^{\Gamma_i}(U_i-tV_i)\rangle
=P_o(U_i)-2t z_o+t^2 P_o(V_i)
$$
for every real $t$. The identity follows by swapping bra and ket on that prefix, using real letters. It holds for arbitrary product words $X,Y$ in the alphabet, as required by the Lean tests.

By completeness $\sum_o z_o=r^k$. The selected $P_o(U_{f(o)})$ sum to at most the sum of all omission errors in the window. The selected $P_o(V_{f(o)})$ sum to at most $k+1$, by summing over all $i$ first and using completeness for each $V_i$. Thus $2t r^k-t^2(k+1)\le\sum_{i\in W} e_i$. Take $t=r^k/(k+1)$ and then bound the sum by $(k+1)\max e_i$.

For clarity, each fully separable positive effect is a finite sum of positive product operators, absorbing coefficients into a factor. If defined by closure, normalize nonzero effects by trace and apply compactness of the convex hull of product density matrices and finite-dimensional Carathéodory. Replacing each effect by its summands with the same report preserves completeness and errors. The sum of the extreme off-diagonals equals $r^{n-1}\ne0$ for $r>0$, so one refined term has nonzero extreme off-diagonal. Every local factor then has a nonzero cross element, hence positive diagonals on both letters by positivity. This term has positive probability on every string. Its list must include all labels for zero error. Quantitatively, products satisfy $P_o(X)P_o(Y)=P_o(U_i)P_o(V_i)$, so their PSD minor inequality implies the same quadratic test. Finite-round LOCC effects are separable by refining to product Kraus branches. The PPT proof also covers limits retaining the stated cut conditions. A single bipartition or a mixture of effects PPT on different cuts does not supply these hypotheses.

### Classical comparison

For two distinct or identical memoryless classical letters with overlapping finite supports, repeat a common symbol at all sites. This transcript has positive probability under every label. Any randomized zero-error report on it must include all $n$. For disjoint supports the position is read exactly. Measuring sites individually with arbitrary adaptive classical processing is already covered by the separable bound. These comparisons concern the stated product source and always-valid lists. Unrestricted classical encodings of the label, abstention and entanglement-assisted local protocols are outside the comparison.
