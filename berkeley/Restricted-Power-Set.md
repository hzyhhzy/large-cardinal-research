# A club Berkeley cardinal with Power Set restricted to $L$

*Research draft, paper proof only.* [Back to the results](../README.md) · [The obstruction in full ZF](No-Berkeley.md)

Let $T$ be ZF with Power Set replaced by **Power Set in the constructible universe**. Keep full Separation and Replacement. We also include Strong Collection. The replacement for Power Set is the single sentence

```math
\forall a\in L\ \exists b\in L\ \forall x\in L
\quad (x\in b\ \longleftrightarrow\ x\subseteq a).
```

The following two results have different hypotheses.

**1. Arithmetic and well-orders.** $T$ and ZF prove exactly the same first-order arithmetic sentences and exactly the same well-order assertions for recursive orders. In particular they have the same proof-theoretic ordinal under the provable recursive well-order convention.

**2. Conditional model theorem.** Work in ZF. Suppose $\lambda$ is totally Reinhardt and there is an elementary embedding

```math
p:V_{\lambda+1}\longrightarrow V_{H+1},\qquad
\mathrm{crit}(p)=\lambda,\qquad p(\lambda)=H.
```

Then there is a transitive set $N$ satisfying $T$ in which **$\lambda$ is club Berkeley and is the unique Berkeley cardinal**. The actual $`V_{\lambda+1}`$ belongs to $N$ and has no power set in $N$.

The second result gives a relative implication. The consistency of the two large-cardinal assumptions is unsettled here. In fact a weaker, one-step hypothesis suffices, as explained in Sections 2 and 7. The first result compares the **base theories**. Adding a club Berkeley cardinal changes the question.

We use the [definitions in Bagaria's lecture, pp. 10 and 12–16](https://events.math.unipd.it/aila2017/sites/default/files/BAGARIA.pdf#page=10). In a model without Power Set the quantifiers over sets, functions and clubs range over the sets of that model. An ordinal $\delta$ is club Berkeley if it is an uncountable regular cardinal and for every transitive $z$ with $\delta\in z$ and every closed unbounded $C\subseteq\delta$ there is an elementary embedding $j:(z,\in)\to(z,\in)$ whose least moved ordinal belongs to $C$. For Berkeley the critical points must be unbounded in $\delta$ for each such $z$. For proto-Berkeley one critical point below $\delta$ suffices.

## 1. What the base theory proves

ZF proves every axiom of $T$. For Strong Collection, bound the least ranks of witnesses on a given set by Replacement, then collect the witnesses up to that bound. The relativized axiom follows from the constructible universe theorem.

Conversely, in the absence of Power Set one can still form $`\mathrm{Def}(A)`$ for a set $A$. Satisfaction for a set structure uses finite tuples and recursion on formulas. Replacement on formula codes and finite parameter tuples collects its definable subsets. Recursion along set ordinals gives the $`L_\alpha`$ hierarchy. Its union $L$ is a transitive class containing all ordinals.

Here is the reflection argument needed for the reverse interpretation. For any fixed finite list of formulas include all subformulas. Given $`L_\xi`$, for each existential subformula and each parameter tuple from this level, record the first level with a witness to the formula evaluated in $L$, using zero if there is none. Evaluation in $L$ is individual relativization of each fixed formula. Replacement gives a common next level, which we take strictly larger. Iterate for $\omega$ steps. At the supremum the witness test gives agreement with $L$ on the entire list.

Separation in $L$ follows by defining the required subset over a sufficiently high reflecting level. For Replacement in $L$, first use external Replacement for the unique outputs defined by the relativized formula. Bound their constructible levels, then define the range over a reflecting level above this bound and the parameters. Pairing, Union and Infinity are available by the construction, and Extensionality and Foundation follow by transitivity. Power Set in $L$ is the added axiom. Thus $T$ proves each relativized ZF axiom. This argument also works if the separate Strong Collection scheme is omitted.

The natural numbers and arithmetic operations agree between $L$ and the ambient universe. Further, if ZF proves that a recursive relation is a well-order, $T$ proves that its copy in $L$ has an ordinal ranking in $L$. That ranking rules out any nonempty subset without a least element in the ambient universe as well. This proves both assertions in result 1.

## 2. A sufficient local hypothesis

Call a height $\lambda$ **closed for this proof** if it is an uncountable regular cardinal and for each $`\xi\lt \lambda`$ every function from a subset of $`V_\xi`$ to $\lambda$ has bounded range. Such a $`V_\lambda`$ satisfies ZF, even with Separation and Replacement allowing any fixed predicate on it. For Replacement, the ranks of the unique outputs on a set have a common bound by closure.

For an elementary $`q:V_\lambda\to V_\lambda`$ put

```math
q^+(A)=\bigcup_{\xi\lt \lambda} q(A\cap V_\xi)
\qquad(A\subseteq V_\lambda).
```

Use the following condition $S(\lambda)$. The height $\lambda$ is closed for this proof. For every $`A\subseteq V_\lambda`$ and club $C\subseteq\lambda$ there is an elementary $`q:V_\lambda\to V_\lambda`$ with

```math
\mathrm{crit}(q)\in C,\qquad q^+(A)=A,\qquad q^+(C)=C,
```

and there are $`H>\lambda`$ and a predicate $t$ on $`V_H`$ such that

```math
(V_\lambda,\in,q)\prec(V_H,\in,t).
```

The last display means **elementary inclusion** with the graphs named as predicates. Ordered pairs in the graphs are coded in the corresponding ranks. Different graphs may have different target heights. Only one proper extension of each selected graph is required.

To derive this condition from the hypotheses in the introduction, first note that $p$ fixes $`V_\lambda`$ pointwise by rank induction. Its critical point is an uncountable limit ordinal. A function from a subset of $`V_\xi`$, $`\xi\lt \lambda`$, cofinal in $\lambda$ could be coded by its graph in $`V_{\lambda+1}`$. Its domain and all its values would be fixed, while the image graph would have to be cofinal in $H$. This proves closure, including regularity. The same closure condition is expressible in $`V_{\lambda+1}`$ using such graphs and transfers to $H$.

The consequence of total Reinhardtness used here is that for each $`P\subseteq V_\lambda`$ some $`\kappa\lt \lambda`$ can be the critical point of elementary self-embeddings $q$ preserving $P$ in the sense $q^+(P)=P$, with $q(\kappa)$ arbitrarily high in $\lambda$. Use finite tags to combine $A,C$ into $P$. Take $q(\kappa)$ above the first point of $C$ strictly above $\kappa$. If $\kappa\notin C$, closedness bounds $C\cap\kappa$ by some $`\eta\lt \kappa`$. Then the first point of $C$ above $\eta$ is fixed by $q$, a contradiction. Indeed $q^+(C)=C$ gives $`q(C\cap V_\xi)=C\cap V_{q(\xi)}`$ for every $`\xi\lt \lambda`$, so a sufficiently long initial segment computes this same first point. Finally take $t=p(q)$. Relativizing each formula to $`V_\lambda`$ and applying $p$ gives the required elementary inclusion.

## 3. Simultaneous fixation of finitely many parameters

Assume $S(\lambda)$. Let $\theta$ be the first height above $\lambda$ for which $`W=V_\theta`$ satisfies ZF. Any target $`V_H`$ in Section 2 qualifies, so $\theta$ exists. Put $`X=V_{\lambda+1}`$. In particular, $X\in W$.

**Lemma.** Given finitely many ordinals below $\theta$, finitely many members of $X$ and a club $C\subseteq\lambda$, there is an elementary $s:W\to W$ fixing all the specified parameters and $\lambda$, with $`\mathrm{crit}(s)\in C`$.

**Proof.** Encode the low parameters by finite tags in one predicate $`A\subseteq V_\lambda`$. Choose $q,H,t$ by $S(\lambda)$. The predicate $t$ is the graph of an elementary self-embedding of $`V_H`$. For each pure formula the assertion of preservation of truth for it transfers by the elementary inclusion. This is uniform in the formula code, by forming the formula asserting equivalence on a tuple and its coordinatewise image. Also $`(V_H,\in,t)`$ satisfies Separation and Replacement for formulas using $t$, by the closure property of $`V_\lambda`$ and the inclusion.

Choose a limit $`\gamma\lt H`$ above $\lambda+\omega$ and the prescribed ordinals, also above $\theta$ if $`\theta\lt H`$, such that $t(\gamma)=\gamma$. Starting sufficiently high, iterate $`\gamma_{i+1}=t(\gamma_i)+1`$ for $\omega$ steps and take the supremum. The sequence belongs to $`V_H`$ by Replacement with $t$, and elementarity gives the equality at its supremum. This does not require any assumption about the external cofinality of $H$.

Let $`b=t\upharpoonright V_\gamma`$. This graph belongs to $`V_H`$ and is elementary on $`V_\gamma`$. For $`n\lt \omega`$ let $`b_n=t^n(b)`$, with ordinary finite iteration on the set $b$. All $`b_n`$ are elementary self-embeddings of $`V_\gamma`$. The sequence belongs to $`V_H`$ and $t$ sends it to its tail. If some ordinal below $\gamma$ is moved by infinitely many $`b_n`$, the least such ordinal is unchanged by deleting the first entry. It is therefore fixed by $t$. It is fixed by $`b_0`$ and, on applying $t$ repeatedly, by every $`b_n`$. This is a contradiction. It follows that all sufficiently late $`b_n`$ fix our finite list of ordinals, $\lambda$ and also $\theta$ when $`\theta\lt H`$.

For clarity, $`b_n`$ here only records a bounded restriction. The corresponding maps on the entire $`V_H`$ are

```math
t_n=\bigcup_{\xi\lt H}t^n(t\upharpoonright V_\xi).
```

They are elementary. Indeed $`t[V_\xi]\subseteq V_{t(\xi)}`$. For any fixed formula, the set of tuples from $`V_\xi`$ satisfying it in $`V_H`$ is definable inside $`V_H`$ from $\xi$ by that very formula. The restriction of $t$ preserves and reflects membership of tuples in these sets at the respective levels $\xi,t(\xi)$. Apply $t^n$ to this set assertion and use cofinality of $`t^n[H]`$ in $H$. The restrictions agree on overlaps, giving the claimed elementarity and $`t_n\upharpoonright V_\gamma=b_n`$.

On $`V_\lambda`$ the map $`t_n`$ equals the union of $`q^n(q\upharpoonright V_\xi)`$ for $`\xi\lt \lambda`$, since $t$ extends $q$ and $`q^n[\lambda]`$ is cofinal in $\lambda$. Its critical point is $`q^n(\mathrm{crit}(q))\in C`$. For each of the original low predicates $B$ the equations

```math
q(B\cap V_\xi)=B\cap V_{q(\xi)}
```

persist for these new low maps. To see this, apply $q^n$ to the evaluation of $`q\upharpoonright V_\eta`$ at $`B\cap V_\xi`$ for $`\xi\lt \eta\lt \lambda`$. The equations for $q$ identify the new input and output at the cutoffs $q^n(\xi)$ and $q^{n+1}(\xi)$. These cutoffs are cofinal. Consequently, once $`t_n`$ fixes $\lambda$, it fixes $B$ as a set by taking the union over the cutoffs. For a sufficiently late $n$ let $`s=t_n\upharpoonright W`$. When $`\theta\lt H`$ we used that $`t_n(\theta)=\theta`$, and when $\theta=H$ no restriction is necessary. This proves the lemma. $\square$

## 4. A transitive model with Strong Collection

All constructions in this section take place in $W$. Write $`\mathrm{OD}_X`$ for definability from finitely many ordinals and finitely many **members** of $X$. Use the usual uniform definition by unique definability over a rank segment of $W$, with the height included among the ordinal parameters. Finite reflection gives the same notion as definability over $W$. A name can be taken to be a pair $(\alpha,x)$ where $\alpha$ codes the formula, height and ordinal parameters, and $x\in X$ codes the low parameters. Finite tuples of subsets of $`V_\lambda`$ and finite tags can be coded into one subset of $`V_\lambda`$ with definable decoding.

Say that a set is *covered* if it is the range of an $`\mathrm{OD}_X`$ function with domain a subset of $X$. Define

```math
N=\lbrace z:\mathrm{tc}(\lbrace z\rbrace)\text{ is covered}\rbrace.
```

Here the transitive closure includes $z$ itself. The definition gives a set in $W$. Indeed, even ignoring definability, a surjection onto the indicated transitive closure determines an equivalence relation and a membership relation on a subset of $X$, together with one index for $z$. The possible codes form a set. Taking the well-founded extensional collapse of each valid quotient and evaluating the marked index bounds all possible $z$ by a set. Use Separation for the displayed condition. In particular $N$ is definable in $W$ from $\lambda$.

Every $z\in N$ is $`\mathrm{OD}_X`$ by evaluating a cover at one argument. Restricting covers to smaller transitive closures proves transitivity. The identity on $X$, with an extra tag for $X$ itself, gives $X\in N$. Pairing and Union follow by combining covers with finite tags and adding the resulting set as a new value. Whenever $y\subseteq z\in N$ and $y$ is $`\mathrm{OD}_X`$, restricting the old cover and adding $y$ shows $y\in N$. Relativizing formulas to $N$ now gives full Separation. Extensionality, Empty Set, Infinity and Foundation follow by transitivity and $X\in N$.

**Strong Collection.** Suppose that in $N$, for every $u\in a$ there is some $v$ satisfying $\varphi(u,v,\vec d)$, where $a,\vec d\in N$. For each $u$ take the least ordinal $\alpha(u)$ such that for some $x\in X$ the name $(\alpha(u),x)$ defines a pair $(v,g)$ with $v$ a witness in $N$ and $g$ an $`\mathrm{OD}_X`$ cover of $`\mathrm{tc}(\lbrace v\rbrace)`$. Such a name exists by the preceding paragraph. Keep **every** suitable $x$ at that least ordinal. Let $b$ be the set of all the resulting $v$.

The set $b$ is $`\mathrm{OD}_X`$. To cover its transitive closure, use one low input to obtain $u$ from the cover of $a$, a second for the name parameter $x$, and a third for an argument of $g$. Pack the three into one member of $X$ and add one tag for $b$. This is an $`\mathrm{OD}_X`$ cover, so $b\in N$. Every input has a witness in $b$ and every member of $b$ serves some input. No choice of representatives was used. This proves Strong Collection and hence Replacement.

**Failure of Power Set.** The model contains $`V_\lambda`$ and every actual subset of it. Its $`V_{\lambda+1}`$ is exactly $X$. If it had a power set $Y$ of $X$, there would be a partial $`\mathrm{OD}_X`$ surjection $g:X\rightharpoonup Y$. The set

```math
\lbrace x\in\mathrm{dom}(g):x\notin g(x)\rbrace
```

is an $`\mathrm{OD}_X`$ subset of $X$ and hence belongs to $N$. It would have to occur as a value of $g$, which is impossible.

## 5. Power Set in the constructible universe

Put $`K=N\cap\mathrm{Ord}`$ in $W$. It is the first ordinal that is not covered. Indeed each ordinal below $K$ has a cover by restriction, and a cover of $K$ would give one of $`\mathrm{tc}(\lbrace K\rbrace)`$ by adding a single tag. In particular $`K>\lambda`$.

Let $q$ be any of the low embeddings from Section 2, with critical point $\kappa$. In $W$ form

```math
U=\lbrace B\subseteq\kappa:\kappa\in q(B)\rbrace.
```

The graph $q$ belongs to $X$, and $`U\in V_\lambda`$. This is a nonprincipal $\kappa$-complete ultrafilter on $\kappa$. All sequences of fewer than $\kappa$ subsets of $\kappa$ are in $`V_\lambda`$, and $q$ fixes their index ordinals. The critical point is uncountable.

Inside $W$ let $J$ consist of the sets hereditarily definable from ordinals and **one fixed parameter** $U$. In this definition elements of $U$ are not allowed as arbitrary extra parameters. The usual HOD argument with $U$ named gives $J\models\mathrm{ZFC}$ as an inner class of $W$. The well-order uses the least ordinal code of a definition with that fixed parameter. Although $U$ need not belong to $J$, the trace $U\cap J$ belongs to $J$. It is definable from $U$ and its elements are hereditarily so definable. It witnesses measurability of $\kappa$ in $J$.

Every member of $J$ is $`\mathrm{OD}_X`$ since $U\in X$. If $J$ had a surjection from an ordinal $`\alpha\lt K`$ onto $K$, composing with a cover of $\alpha$ would cover $K$. Thus $K$ is an uncountable cardinal in $J$.

Apply [Silver's theorem as stated in Woodin, *The HOD Dichotomy*, slide 11](https://sms.wgtn.ac.nz/foswiki/pub/Events/NZMRI2017/Slides/lectureIII-F.pdf#page=11) **inside** $J$. In a ZFC universe with a measurable cardinal, each uncountable cardinal is a regular limit cardinal in its constructible universe. Thus $K$ is inaccessible in $L^J$ by GCH there, so $`L_K^J\models\mathrm{ZFC}`$. The classes $J,W$ have the same ordinals, and $N$ computes every $`L_\alpha`$ for $`\alpha\lt K`$ correctly by transitivity and the recursion in Section 1. It follows that

```math
L^N=L_K^W=L_K^J\models\mathrm{ZFC}.
```

This proves the remaining axiom of $T$.

## 6. Existence and uniqueness inside the model

Fix a transitive $z\in N$ with $\lambda\in z$, and a club $C\subseteq\lambda$ in $N$. Clubness is absolute, and regularity of $\lambda$ is inherited by $N$. Take an $`\mathrm{OD}_X`$ partial surjection $g:X\rightharpoonup z$ by restricting a cover. Apply Section 3 to the parameters of a name for $z$, and to $C$. The resulting $s:W\to W$ fixes $z,\lambda$ and has critical point in $C$. Hence $j=s\upharpoonright z$ is an elementary self-embedding of $z$ by relativization and has this same critical point.

It is essential that the witness graph belong to $N$. The graph $`s\upharpoonright V_\lambda`$ is coded by a member of $X$. For every $A\in X$,

```math
s(A)=\bigcup_{\xi\lt \lambda}s(A\cap V_\xi)
```

since $s(\lambda)=\lambda$ and $`s[\lambda]`$ is cofinal in $\lambda$. Therefore $u=s\upharpoonright X$ is $`\mathrm{OD}_X`$. So is $s(g)$ by elementarity and $s(\lambda)=\lambda$. Now

```math
j(g(x))=s(g)(u(x))\qquad(x\in\mathrm{dom}(g))
```

shows that the entire graph $j$ is $`\mathrm{OD}_X`$. It is a subset of $z\times z\in N$, so Section 4 gives $j\in N$. Satisfaction for this set structure is absolute by the finite-tuple and formula recursion of Section 1. This proves club Berkeleyness inside $N$.

For uniqueness we use the [ZF obstruction to a single proto-Berkeley cardinal](No-Berkeley.md). The following observation applies beyond this particular model.

**Local obstruction.** In ZF without Power Set, if $\delta$ is Berkeley and the full $`V_\delta`$ exists, then no ordinal $`\epsilon\lt \delta`$ is proto-Berkeley.

Indeed let $`y=V_\delta\cup\lbrace V_\delta,\delta\rbrace`$ and apply the Berkeley condition to $`y\cup\lbrace y,\lbrace y,V_\delta\rbrace\rbrace`$ and choose a critical point $\mu$ strictly between $\epsilon$ and $\delta$. The top pair is the unique element belonging to no other element of this transitive set, and its members are distinguished by membership. Restrict to obtain an elementary self-embedding of $`V_\delta`$ with critical point $\mu$. As in Section 2, $\mu$ is closed for this proof. Any proposed cofinal function from a subset of a lower rank to $\mu$ belongs to $`V_\delta`$, since $\delta$ is a limit ordinal. The full $`V_\mu`$ therefore satisfies ZF. If $\epsilon$ were proto-Berkeley, all the required witness graphs for transitive sets in $`V_\mu`$ would belong to $`V_\mu`$ by their rank. This contradicts the ZF obstruction there.

In $N$ the local obstruction excludes smaller Berkeley cardinals. To exclude a larger one, let $`\delta>\lambda`$ be a proposed Berkeley cardinal of $N$. Take a partial surjection $f:X\rightharpoonup\delta$ from the construction of $N$. It is in $N$ since it is an $`\mathrm{OD}_X`$ subset of $X\times\delta$. In $N$ take a transitive set $y$ containing $\delta$ and a tuple $a$ naming $X,f,\lambda$ as elements. Apply the Berkeley property to

```math
y\cup\lbrace y,\lbrace y,a\rbrace\rbrace
```

with critical point strictly above $\lambda$. The restriction to $y$ fixes the named parameters by the same top-pair argument. Its restriction to $X$ is elementary and fixes every element of $X$ by rank induction, so it fixes every value of $f$, contradicting a critical point below $\delta$. This proves uniqueness. In particular $N$ has no limit club Berkeley cardinal. The local obstruction alone does not decide what happens in other models where even the rank at the proposed upper cardinal fails to exist.

## 7. What the assumptions buy

The original hypotheses give many instances of the sufficient condition $S$ below $\lambda$. More precisely,

```math
\lbrace \alpha\lt \lambda:V_\lambda\models S(\alpha)\rbrace
\quad\text{is stationary in }\lambda.
```

To prove this, work first at the target $H=p(\lambda)$. Given $A,C$ at $\lambda$, choose $q$ as in Section 2. We have

```math
(V_\lambda,\in,q)\prec(V_H,\in,p(q)).
```

There is a height $\eta$ strictly between $\lambda$ and $H$ at which the right-hand structure has an elementary initial segment, with the predicate restricted. For each $`\xi\lt H`$ bound the ranks of least-rank witnesses for all existential formulas and parameter tuples from $`V_\xi`$. A common bound exists by closure of $H$, since the formula codes and tuples fit in a bounded rank. Close a height above $\lambda$ under these bounds in $\omega$ steps, using regularity of $H$. The witness test proves elementarity. All of this uses satisfaction for the set structure in the ambient ZF universe. We did not choose any family of witnesses.

By the two inclusions, $`(V_\lambda,\in,q)`$ is elementary in that intermediate structure. The structures and this verification now lie inside $`V_H`$. Hence $`V_H\models S(\lambda)`$. Given any club $D\subseteq\lambda$, we have $\lambda\in p(D)$ by closedness. In $`V_{H+1}`$ there is thus an ordinal in $p(D)$ satisfying $S$ in $`V_H`$. Pull back by $p$ to prove the display.

In particular, under the original assumptions the model $N$ has stationarily many $`\alpha\lt \lambda`$ for which **some transitive set in $`V_\lambda`$** models $T$ with $\alpha$ club Berkeley and the correct $`V_{\alpha+1}`$. Indeed, apply Sections 3–6 inside $`V_\lambda`$ to each such instance of $S$. All subsets of $\lambda$ agree between $N$ and the ambient universe. The uniqueness theorem in Section 6 explains why the smaller cardinals have the property only in their respective models.

Finally, the distinction between the base theory and the theory with a cardinal is substantive. Already $T$ plus a single proto-Berkeley cardinal implies that $L$ has an inaccessible cardinal. Given the proposed $\delta$, apply the hypothesis to the transitive set $`(V_\eta)^L`$ for a limit $`\eta>\delta+\omega`$. Let $`\mu\lt \delta`$ be the resulting critical point. In $L$ every function from a subset of $`(V_\xi)^L`$, $`\xi\lt \mu`$, cofinal in $\mu$ would be in this set structure. Its domain and every input and value would be fixed, which is impossible since $\mu$ moves. Here the embedding fixes all of $`(V_\mu)^L`$ pointwise by rank induction. Thus $\mu$ is uncountable regular and strong limit in $L$, which satisfies Choice. In particular this extension of $T$ proves the existence of a transitive set model of ZFC, and hence its consistency.

The conditional construction, the local obstruction, and the lower bound leave open here whether $T$ alone rules out a Berkeley cardinal.
