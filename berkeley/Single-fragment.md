# The finite test for a single proto-Berkeley ordinal

[Elementary-embedding proof](No-Berkeley.md) · [Earlier finite comparison lemmas](Finite-fragment.md) · [Lean verification](lean/README.md)

**Theorem.** In ZF, for every ordinal $\delta$ there is a transitive set $M$ with $\delta\in M$ on which no map $j:M\to M$ has both of the following properties.

* It moves an ordinal below $\delta$.
* It preserves and reflects membership, is injective, preserves unordered pairs, and sends elements belonging to no member of $M$ to elements with that same property.

Here preservation of pairs means $`j(\lbrace x,y\rbrace)=\lbrace j(x),j(y)\rbrace`$ when $`\lbrace x,y\rbrace\in M`$. Every elementary embedding meets the four tests on the second line. The least moved ordinal exists whenever the first condition holds.

This is a guide to the [closed sentence](lean/Single.lean) proved in Lean. It explains the changes from the earlier [two-cardinal obstruction](Finite-fragment.md). The main new step obtains two distinct images of a height from one putative proto-Berkeley ordinal. Each image can come from a different transitive set.

## 1. The comparison lemmas in use

Assume towards a contradiction that $\delta$ always has such a map. By [the fixed parameter construction](Finite-fragment.md#1-four-formulas) one may require the map to fix any one prescribed parameter. In particular it can be asked to preserve finitely many operations or predicates on specified set domains by fixing their tables. All the tables used here are first-order definable with set parameters.

Call $h$ thin if, for each $`x\lt h`$, no subset of $\mathcal P^2(x)$ surjects onto $h$. Write $\mathcal W(h)$ for the ultrafilters $D$ on $h$ for which the strict comparison of $h$-valued functions modulo $D$ is well-founded. For $`x\lt h`$ the auxiliary family on $x$ also requires every function to have comparison rank less than $h$. This additional bound is part of the definition. It does not follow just from well-foundedness at a singular height.

We use three facts from [Sections 2 and 3 of the comparison argument](Finite-fragment.md#2-ranks-on-functions), with the predicates $T$ and $M$ of [Section 3](Finite-fragment.md#3-traces-and-fixed-ultrafilters).

1. For thin $h$, the local comparison of ultrafilters on $h$ is well-founded. Its rank is denoted by $`\rho_h`$. The rank values are below any thin $`L>h`$, by the bound on partial surjections from $\mathcal P^2(h)$.
2. If $T(e,h,h)$ holds and $`\beta\lt e(h)`$, then $`D_\beta=\lbrace A\subseteq h:\beta\in e(A)\rbrace`$ belongs to $\mathcal W(h)$. Evaluation at $\beta$ gives a strictly increasing ordinal measure on the function comparison.
3. Suppose $h$ is thin, $D,p(D)\in\mathcal W(h)$, and $M(p,h,D)$ holds. Equal comparison ranks imply $p(D)=D$. In turn $p(D)=D$ implies $`\lbrace x\lt h:p(x)=x\rbrace\in D`$.

These facts concern sets inside the model. In particular, the well-foundedness assertion uses the minimal-element definition.

## 2. Local tables

For each ordinal $a$ put

```math
X_a=\mathcal P^5((a+1)\cup\omega),\qquad
\mathcal S_a={}^{\omega}(\mathcal P^2(a)).
```

In [LocalRows.lean](lean/LocalRows.lean) we construct a row $m(a,-)$ on $`X_a`$. A candidate $`t:X_a\to X_a`$ at $a$ must send each $`x\lt a`$ to an ordinal in $`[x,a)`$. At each $`x\lt a`$ fixed by $t$ require the following.

* For each $D\in\mathcal W(x)$ we have $M(t,x,D)$ and $t(D)\in\mathcal W(x)$. If $`\rho_x(D)\lt a+1`$, require $`t(\rho_x(D))=\rho_x(t(D))`$.
* For every $`R\in\mathcal S_x`$, fixing all $R(n)$ must imply $t(R)=R$. When $t(R)=R$ and $`m(x,R)\lt x`$, also require $t(m(x,R))=m(x,R)$.

The rank operation in these tests is the total set operation of [Rank.lean](lean/Rank.lean) and [Ketonen.lean](lean/Ketonen.lean). Only at thin ordinals do we use its interpretation as the rank of a well-founded comparison. The code uses a unique description with empty-set default.

For $`S\in X_a`$ let $m(a,S)$ be the least $`x\lt a`$ moved by some candidate $t$ passing the tests

```math
B_a(t)=\lbrace y\lt a:y\lt t(y)\rbrace\notin S(n)\qquad(n\lt \omega).
```

Use the empty set if there is no witness. For arbitrary sets, function application has the same empty-set default if the output is not unique. Only earlier rows enter this definition. The row at $a$ agrees in any two initial segments of the recursion containing $a$, by induction on their common domain. In particular $m(a,S)$ is first-order definable from $a,S$ independently of any upper height.

For thin $`h>\delta`$ and $S:\omega\to\mathcal W(h)$ we have

```math
m(h,S)\lt \delta
```

and there is a candidate $t$ passing $S$ that moves this very ordinal. Indeed, request a map fixing $h,S$, with the [finite tables](Finite-fragment.md#5-the-two-maps-supplied-by-the-hypotheses) at height $h+1$, including the table of earlier rows. Its restriction to $`X_h`$ is a candidate. It fixes every natural number and every $S(n)$. Fact 3 gives the tests. Since it moves some ordinal below $\delta$, the least such move among all passing candidates is also below $\delta$. This is `WeakProto.localWitness`.

## 3. Two maps with a common restriction

[ThinHeights.lean](lean/ThinHeights.lean) first proves that thin ordinals are unbounded. For a set $A$, bound the ranks of all points in all well-founded binary relations on $A$ by a single ordinal $b(A)$. This uses Replacement on sets. A surjection from a subset of $A$ onto an ordinal pulls the ordinal order back to a well-founded relation on $A$ by leaving other points isolated. Each point in the subset then has rank at least its image. Thus every ordinal so obtained is at most $b(A)$. Start above any given ordinal and iterate

```math
a\longmapsto\max\lbrace a+1,b(\mathcal P^2(a))+1\rbrace
```

through the natural numbers. The supremum is thin, since a surjection onto it from a subset of $\mathcal P^2(x)$ would already violate the bound at a term above $x$.

For a thin $h$, consider the predicate $P(h,j)$ in [Landings.lean](lean/Landings.lean). It requires the following transport laws, with $k=j(h)$.

* The ordinal $k$ is thin. We have $T(j,h,h)$, and $j$ maps $h$ strictly increasingly into $k$.
* For $D\in\mathcal W(h)$ we have $j(D)\in\mathcal W(k)$. For $`S\in\mathcal S_h`$ we have $`j(S)\in\mathcal S_k`$, $j(S(n))=j(S)(n)$ and $j(m(h,S))=m(k,j(S))$.
* For a candidate $t$ at $h$, its image meets the candidate tests at $k$, $`j(B_h(t))=B_k(j(t))`$, and $j(t(x))=j(t)(j(x))$ for all $`x\lt h`$.

Every bounded set of heights can be handled by a single request for finite tables. For example the test for candidates is a predicate on pairs $(h,t)$, with $`h\lt \theta`$ and $t$ in the union of all function sets $`X_h^{X_h}`$ for $`h\lt \theta`$. The other tables use the same device. The predicate $P$ itself does not depend on $\theta$. Its conclusions concern only the displayed applications. When defining $P$ on arbitrary sets we need no assertion of full elementarity.

Suppose that the image $j(h)$ under these conditions were uniquely determined by $h$ and $z=j\restriction\delta$ whenever $h$ is thin and $`h>\delta`$. Then we could define $F(h,z)$ by taking this unique value, with empty-set default if undefined. We use the restriction graph $x\mapsto j(x)$ for $`x\lt \delta`$.

By recursion on $`i\lt \delta`$, let $`H_i`$ be a thin ordinal above $\delta$ and above every ordinal of the form

```math
F(H_x,z),\qquad x\lt i,\quad z:\delta\to\delta.
```

These predictions form a set by Replacement. Take the least thin ordinal above the successor of the supremum of the indicated ordinals and $\delta$. Request $P$ simultaneously for thin heights below a bound on the range of $H$. In the same request require a response $j$ mapping $\delta$ increasingly into itself and preserving application of $H$. If $`c\lt \delta`$ is its critical point, then $`c\lt j(c)\lt \delta`$. For $z=j\restriction\delta$ we obtain

```math
H_{j(c)}=j(H_c)=F(H_c,z)\lt H_{j(c)}.
```

This rules out the prediction. As proved in [Escape.lean](lean/Escape.lean), we can therefore take a thin $`h>\delta`$ and two witnesses to $P$ such that

```math
k=d(h)\lt L=e(h),\qquad d\restriction\delta=e\restriction\delta .
```

No choice of a sequence of embeddings is required.

## 4. The contradiction

[TwoMaps.lean](lean/TwoMaps.lean) uses a single recursion on the natural numbers.

```math
\beta_0=k,\qquad
S(n)=\lbrace A\subseteq h:\beta_n\in e(A)\rbrace,\qquad
\beta_{n+1}=\rho_k(d(S(n))).
```

Every seed is below $L$. Indeed $S(n)\in\mathcal W(h)$ by Fact 2, so $d(S(n))\in\mathcal W(k)$, and Fact 1 gives the next bound.

By Section 2 we have $`x=m(h,S)\lt \delta`$ and a candidate $t$ passing $S$ and moving $x$. Put $p=e(t)$. The tests force $`p(\beta_n)=\beta_n`$ for every $n$. Otherwise $`\beta_n`$ belongs to $`B_L(p)=e(B_h(t))`$, contradicting $`B_h(t)\notin S(n)`$.

In particular $p(k)=k$. Since $p$ fixes $`\beta_{n+1}`$ and $`\beta_{n+1}\lt L`$, its tests at $k$ and Fact 3 give $p(d(S(n)))=d(S(n))$. Hence $p$ fixes the list $d(S)$. As $d(x)=m(k,d(S))\in k$, the earlier-row condition gives $p(d(x))=d(x)$. Finally $`x\lt \delta`$ implies $d(x)=e(x)$, and

```math
d(x)=p(d(x))=p(e(x))=e(t(x))>e(x)=d(x).
```

This proves the theorem. The only use of agreement below $\delta$ was at the ordinal $x$.

## 5. From models to a finite proof

[Single.lean](lean/Single.lean) expresses the theorem as a closed sentence with equality and membership as its only atomic relations. [Verify.lean](lean/Verify.lean) proves both truth in every model of the displayed ZF axioms and existence of a finite tableau proof. For the second assertion, if there were no proof then the negation would extend to an open saturated branch. Its names modulo equality would form a countermodel, as shown in [Countermodel.lean](lean/Countermodel.lean).
