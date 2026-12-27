# Two embeddings and a countable test against proto-Berkeley cardinals

*Research draft. Independent checks of the argument are welcome. A [companion proof](Single-fragment.md) follows the [Lean verification](lean/README.md) using four fixed formulas in place of full elementarity.*

## Abstract

We give a ZF argument against the existence of a proto-Berkeley cardinal. A recursion on failure heights yields two elementary embeddings which agree on all ordinals below the proposed cardinal but send a higher ordinal to different heights. We construct a countable sequence of ultrafilters from one embedding, using the other to recalibrate the ordinal tests. The resulting self-embedding must both fix and move a least critical point. The argument uses neither a choice principle nor a class embedding.

## 1. The hypothesis

**Theorem.** ZF proves that there is no ordinal $\delta$ such that every transitive set $M$ with $\delta\in M$ admits an elementary self-embedding of $(M,\in)$ with critical point below $\delta$.

For a cardinal $\delta$ this is the negation of the proto-Berkeley hypothesis of [Bagaria, Koellner and Woodin, Section 3](https://par.nsf.gov/servlets/purl/10149501#page=12). In particular the theorem rules out Berkeley and club Berkeley cardinals, with the [definitions in Bagaria’s lecture, pp. 12–15](https://events.math.unipd.it/aila2017/sites/default/files/BAGARIA.pdf#page=12). The proof never requires the critical points to be unbounded in $\delta$. By the critical point we mean the least moved ordinal. All embeddings and sequences in the proof are sets.

Suppose towards a contradiction that $\delta$ satisfies the stated condition. We may obtain an elementary self-embedding of any sufficiently high rank segment $`V_\tau`$ fixing finitely many prescribed elements and having critical point below $\delta$. Indeed let $`b\in V_\tau`$ be the tuple of these elements. Apply the hypothesis to the transitive set

```math
V_\tau\cup\lbrace V_\tau,\lbrace V_\tau,b\rbrace\rbrace.
```

The pair $`\lbrace V_\tau,b\rbrace`$ is the unique element belonging to no other element. Its members are distinguished by $`b\in V_\tau`$. Thus both are fixed, and relativizing formulas to $`V_\tau`$ gives the desired restriction.

Two ingredients are related to [Goldberg's *Measurable cardinals and choiceless axioms*](https://arxiv.org/abs/2106.05916). The recursion below is a set-sized variant of the proof of Lemma 2.4, and the comparison argument is a local version of the method of Theorem 4.2 and Lemma 4.6. We prove the required facts directly.

## 2. Two embeddings with a common restriction

Call an infinite limit ordinal $a$ **closed** if no subset of any $`V_\xi`$ with $`\xi\lt a`$ maps onto $a$. Regularity is not required. For a set $Y$ let $\Theta(Y)$ be the least ordinal which is not the image of a subset of $Y$. This exists by taking fibers and applying Hartogs' theorem to $\mathcal P(Y)$.

Closed ordinals occur arbitrarily high and are closed under increasing limits. For unboundedness start above any given ordinal and repeatedly increase $\xi$ past $`\Theta(V_\xi)`$. The supremum after $\omega$ steps works. For closure, a surjection onto the limit could be restricted to a surjection onto an earlier closed ordinal above the rank of its domain.

For closed $a$ and $`\xi\lt a`$ we have $`\Theta(V_\xi)\lt a`$. Indeed all smaller ordinals occur as lengths of prewellorders on subsets of $`V_\xi`$, and the codes of these prewellorders belong to $`V_{\xi+m}`$ for some fixed finite $m$. If $`\Theta(V_\xi)\ge a`$, taking lengths of the codes with length below $a$ would map a subset of that bounded rank onto $a$. For $`a>\omega`$ we also have $`\xi+\omega\lt a`$ for $`\xi\lt a`$, since $\xi+\omega$ can be coded by pairs from a bounded rank below $a$. Closedness of $a$ is absolute to rank segments of height greater than $a+\omega$.

**Lemma 1.** There is a closed $`h>\delta`$ such that for every limit ordinal $`\nu>h+\omega`$ there is an elementary embedding

```math
j:V_\nu\longrightarrow V_{\nu'},\qquad
j(\delta)=\delta,\qquad j(h)\ge\nu
```

for some limit ordinal $\nu'$.

**Proof.** Otherwise every closed $`h>\delta`$ has a failure height $\nu$. Failure persists at larger limit heights. A purported witness there would restrict to an elementary embedding of $`V_\nu`$ into the corresponding image rank segment.

Define a strictly increasing sequence $H$ of length $\delta$. Start with the least closed ordinal above $\delta$. At successor steps take the least closed failure height for the previous term, above that term plus $\omega$. At limit indices take suprema. This recursion uses only least ordinals. Take a sufficiently high elementary self-embedding $u$ fixing $\delta,H$, with critical point $`c\lt \delta`$. Since $`c+1\le u(c)\lt \delta`$ we have

```math
u(H_c)=H_{u(c)}\ge H_{c+1}.
```

Restriction to $`V_{H_{c+1}}`$ with target $`V_{u(H_{c+1})}`$ contradicts its choice as a failure height. Here and in the restriction argument above, a limit rank segment computes its earlier rank segments correctly, and formulas relativized to such a segment transfer by elementarity. $\square$

All restrictions $j\restriction\delta$ belong to the set of functions $\delta\to\delta$. Some single restriction must occur for arbitrarily high source heights. Otherwise the least bounds for the individual restrictions would form a set of ordinals by Replacement, contradicting Lemma 1. Take one witness $d$ of this type and put $k=d(h)$. Take another witness $e$ of the same type with source height greater than $k+\omega$, and put $L=e(h)$. Thus

```math
\delta\lt h\lt k\lt L,\qquad
d(\delta)=e(\delta)=\delta,\qquad
d\restriction\delta=e\restriction\delta.
```

Both source heights exceed $h+\omega$. The target heights exceed $k+\omega$ and $L+\omega$ respectively, by taking images of $h+\omega$. Hence $k,L$ are closed by elementarity and absoluteness.

## 3. A local rank on ultrafilters

We construct a rank $\rho$ such that an elementary self-embedding of $`V_L`$ fixing $k$ and $\rho(D)$ must fix $D$ for every ultrafilter $D$ used below.

For an ultrafilter $D$ on an ordinal $\lambda$, write $\eta^\lambda/D$ for the quotient of functions $\lambda\to\eta$ by agreement on a member of $D$, ordered by

```math
[f]_D\lt [g]_D\quad\Longleftrightarrow\quad
\lbrace i\lt \lambda:f(i)\lt g(i)\rbrace\in D.
```

All ultrafilters are proper, possibly principal. For $`\lambda\lt k`$ let $`\mathcal W_\lambda`$ consist of the ultrafilters on $\lambda$ such that $\eta^\lambda/D$ is well-ordered for every $`\eta\lt k`$. At the top take

```math
\mathcal W_k=\lbrace D:D\text{ is an ultrafilter on }k\text{ and }k^k/D\text{ is well-ordered}\rbrace.
```

For $\lambda\le k$ and $`D,E\in\mathcal W_\lambda`$, write $`D\lhd_\lambda E`$ if a sequence $w$ of length $\lambda$ satisfies $`w_i\in\mathcal W_i`$ for $E$-almost all $i$ and

```math
A\in D\quad\Longleftrightarrow\quad
\lbrace i\lt \lambda:A\cap i\in w_i\rbrace\in E
\qquad(A\subseteq\lambda).
```

We call $D$ the sum of $w$ against $E$ and put $\varnothing$ at invalid positions.

**Lemma 2.** Below $k$ such sums belong to $`\mathcal W_\lambda`$ whenever $`E\in\mathcal W_\lambda`$ and $w$ is valid $E$-almost everywhere. For all $\lambda\le k$ the relation $`\lhd_\lambda`$ is transitive and well-founded.

**Proof.** First suppose $`\lambda\lt k`$. The sum is an ultrafilter by the finite Boolean operations. Fix $`0\lt \eta\lt k`$. For $f:\lambda\to\eta$ assign to each valid $i$ the ordinal position of $`[f\restriction i]_{w_i}`$ in $`\eta^i/w_i`$, assigning zero elsewhere. All these positions have a common bound below $k$. Indeed all functions $i\to\eta$ for $`i\lt \lambda`$ belong to a single $`V_\xi`$ with $`\xi\lt k`$, so the lengths of the local well-orders are below $`\Theta(V_\xi)\lt k`$. The assigned ordinal functions compare modulo $E$ exactly as the original functions compare modulo the sum. The latter quotient therefore embeds in a well-order. Empty function spaces cause no difficulty.

Prove the second assertion by induction on $\lambda\le k$. Write $`\rho_i`$ for the rank of $`\lhd_i`$ already constructed at $`i\lt \lambda`$, so

```math
\rho_i(W)=\sup\lbrace \rho_i(V)+1:V\lhd_i W\rbrace.
```

Each such rank is below $k$ because the family of ultrafilters on $i$ belongs to a bounded rank below $k$ and the range of a well-founded rank function is an ordinal. If $`\lambda\lt k`$ there is a common bound below $k$ for all $`i\lt \lambda`$, by applying the same $`\Theta(V_\xi)`$ bound to a rank containing all those ultrafilters.

Fix $`E\in\mathcal W_\lambda`$. For every $`D\lhd_\lambda E`$ and every representation $w$ take the position of

```math
[\,i\mapsto\rho_i(w_i)\,]_E
```

in an ordinal function quotient by $E$, using zero off the valid positions. The ordinal codomain is a common positive bound below $k$ for $`\lambda\lt k`$, and is $k$ for $\lambda=k$. Let $`r_E(D)`$ be the least of these positions.

If $`B\lhd_\lambda D\lhd_\lambda E`$, take a minimizing $w$ for $D$ below $E$ and any representation $v$ of $B$ below $D$. For $E$-almost all $i$, the sequence $v\restriction i$ is valid $`w_i`$-almost everywhere. Form its sum $`u_i`$ against $`w_i`$. The first part gives $`u_i\in\mathcal W_i`$ and hence $`u_i\lhd_i w_i`$. Substitution of the two sum formulas, using $(A\cap i)\cap j=A\cap j$ for $`j\lt i`$, shows that $u$ represents $B$ below $E$. It follows that

```math
B\lhd_\lambda E,\qquad r_E(B)\lt r_E(D).
```

Every nonempty subfamily of $`\mathcal W_\lambda`$ thus has a minimal element. Take any $E$ in it and, if necessary, minimize $`r_E`$ over its members below $E$. No sequence of choices is needed. $\square$

Put $`\rho=\rho_k`$. Its range is an ordinal below $L$, since the ultrafilters on $k$ lie in bounded rank below $L$. Its graph therefore belongs to $`V_L`$. The definitions of $`\mathcal W_i`$ and $`\lhd_i`$ for $i\le k$ are absolute to $`V_L`$. All relevant function spaces, subsets testing well-foundedness and representations with invalid positions normalized to $\varnothing$ have rank below $k+\omega$. The externally constructed rank graph is the unique solution in $`V_L`$ to the same rank recursion. Thus $\rho$ is uniquely definable there from $k$, without requiring $`V_L`$ to satisfy Replacement.

**Lemma 3.** If $`r:V_L\to V_L`$ is elementary, $r(k)=k$ and $`D\in\mathcal W_k`$, then

```math
r(D)\ne D\quad\Longrightarrow\quad \rho(D)\lt r(\rho(D)).
```

**Proof.** If the set of fixed ordinals below $k$ belongs to $r(D)$, each $A\subseteq k$ agrees with $r(A)$ there. Thus $A\in D$ iff $r(A)\in r(D)$ iff $A\in r(D)$, giving equality. Otherwise $r$ moves $r(D)$-almost every $`i\lt k`$. At such an $i$ set

```math
w_i=\lbrace A\subseteq i:i\in r(A)\rbrace.
```

This is an ultrafilter because $`i\lt r(i)`$. For every $`\eta\lt k`$, evaluation $`[f]_{w_i}\mapsto r(f)(i)`$ embeds the required quotient into $r(\eta)$, so $`w_i\in\mathcal W_i`$. As $r(A\cap i)=r(A)\cap r(i)$, we have $`A\cap i\in w_i`$ iff $i\in r(A)$ for every moved $i$. This gives $`D\lhd_k r(D)`$, so $`\rho(D)\lt \rho(r(D))=r(\rho(D))`$. $\square$

## 4. The countable test

For $`\beta\lt L`$ set

```math
D_\beta=\lbrace A\subseteq h:\beta\in e(A)\rbrace.
```

This is an ultrafilter on $h$. The map $`[f]_{D_\beta}\mapsto e(f)(\beta)`$ embeds $`h^h/D_\beta`$ into $L$. Consequently $`d(D_\beta)\in\mathcal W_k`$. Indeed the well-order assertion only involves functions $h\to h$, equivalence classes and their subsets of bounded finite rank over $h$. It therefore holds in the source of $d$, and its image is absolute in the target of $d$.

Now perform the deterministic recursion

```math
\beta_0=k,\qquad \beta_{n+1}=\rho(d(D_{\beta_n})).
```

Every term is below $L$. Let $`\vec D=\langle D_{\beta_n}:n\lt \omega\rangle`$. Although its construction uses large parameters, the sequence itself has rank below $h+\omega$, so it lies in the source of $d$. In particular

```math
d(\vec D)=\langle d(D_{\beta_n}):n\lt \omega\rangle .
```

There is no need for the ordinals $`\beta_n`$ themselves to belong to the domain of $d$.

Let $Z$ be the set of all elementary $`t:V_h\to V_h`$ fixing $\delta$, having critical point below $\delta$, and satisfying

```math
\lbrace i\lt h:t(i)=i\rbrace\in D_{\beta_n}\qquad(n\lt \omega).
```

To show $Z$ is nonempty, apply our hypothesis again to obtain a sufficiently high elementary self-embedding $q$ fixing $\delta,h,\vec D$ and with critical point below $\delta$. Each $`D_{\beta_n}`$ is fixed. For any ultrafilter $D$ on $h$ fixed by $q$, the fixed ordinals of $q$ below $h$ form a member of $D$. Indeed define $A\subseteq h$ recursively by

```math
i\in A\quad\Longleftrightarrow\quad i\notin q(A\cap i).
```

At a moved $i$ we have $`i\lt q(i)`$ and hence $i\in q(A\cap i)$ iff $i\in q(A)$. Thus $A$ and $q(A)$ disagree throughout the moved set. That set cannot belong to $D$, since $A\in D$ iff $q(A)\in D$. It follows that $`q\restriction V_h\in Z`$.

## 5. Contradiction

Choose $t\in Z$ with least possible critical point $c$. The map $r=e(t)$ is an elementary self-embedding of $`V_L`$. The tests give

```math
\beta_n\in e(\lbrace i\lt h:t(i)=i\rbrace)=\lbrace i\lt L:r(i)=i\rbrace.
```

In particular $r$ fixes $k$. It fixes $\delta$ because $t$ and $e$ do. For each $n$ it fixes $`\rho(d(D_{\beta_n}))=\beta_{n+1}`$. Lemma 3 gives

```math
r(d(D_{\beta_n}))=d(D_{\beta_n})\qquad(n\lt \omega).
```

Hence $r$ fixes $d(\vec D)$.

The definition of $Z$ uses only $\delta,h,\vec D$. After applying $d$, the same definition with $\delta,k,d(\vec D)$ gives $d(Z)$ inside $`V_L`$. To spell out absoluteness, both the target of $d$ and $`V_L`$ contain every relation on $`V_k`$ and the satisfaction relation for $`(V_k,\in)`$. They compute the same elementary self-embeddings, the same critical points and the same tests. The source computation for $Z$ is equally absolute. Thus $r$ fixes the least critical point of a member of $d(Z)$, namely $d(c)$.

On the other hand $`c\lt \delta`$ and $d\restriction\delta=e\restriction\delta$. Evaluating the image of $t$ at $e(c)$ gives

```math
r(d(c))=r(e(c))=e(t(c))>e(c)=d(c).
```

This contradiction proves the theorem. $\square$
