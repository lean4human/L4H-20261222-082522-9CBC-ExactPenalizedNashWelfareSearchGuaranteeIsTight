# Tightness of the guarantee of the exact penalized Nash welfare search for envy-freeness up to any number of goods

## Original statement

For every penalty $\gamma$ with $1<\gamma\le\varphi=(1+\sqrt5)/2$, every integer $k\ge 1$ and every $\alpha>g_k(\gamma)$, where $g_k(\gamma)=\min\{1/\gamma,\,k(\gamma-1)/(k-(k-1)\gamma)\}$ is the guarantee of Theorem 3.4 and the second term is omitted when $\gamma>(k+1)/k$, there exist an instance with two agents and nonnegative additive valuations and an execution of the exact penalized Nash welfare search (Algorithm 2) with penalty $\gamma$, starting from a singleton allocation of maximum Nash welfare, whose output allocation is not $\alpha$-EF$k$X.

## Source or original work

Georgios Amanatidis, Anna Korfiati, Spyridon Matiatos and Alexandros A. Voudouris, arXiv 2612.02868 version 1, Appendix B, Proposition B.1, pages 28 to 30, referred to in Section 6, Conclusion, third paragraph, page 24.

## Definitions and assumptions

Valuations are additive, $v_i(T)=\sum_{g\in T}v_i(g)$ with real $v_i(g)\ge 0$. A partial allocation $X=(X_i)_{i\in N}$ has pairwise disjoint bundles and pool $P=M\setminus\bigcup_i X_i$; it is complete if $P=\emptyset$, a singleton allocation if $|X_i|=1$ for every $i$, and positive if $v_i(X_i)>0$ for every $i$. Its Nash welfare is $\prod_i v_i(X_i)$ and its penalized Nash welfare is $\Phi_\gamma(X)=\prod_i v_i(X_i)/\gamma^{|X_i|-1}$. The permitted operations are Add, which gives a good of $P$ to an agent; Drop, which returns a good of $X_j$ to $P$ when $|X_j|\ge 2$; and Move, which transfers a good of $X_j$ to another agent when $|X_j|\ge 2$. A positive $X$ is a local optimum if no permitted operation strictly increases $\Phi_\gamma$. An execution of Algorithm 2 starts from a positive singleton allocation, performs permitted operations that strictly increase $\Phi_\gamma$ until it reaches a local optimum, and completes it by envy-cycle elimination (Algorithm 1): while $P\ne\emptyset$, as long as the envy graph, with an edge from $i$ to $j$ when $v_i(X_j)>v_i(X_i)$, has a directed cycle, the bundles are rotated along one so that each agent on it receives the bundle she envies, and then a good of $P$ is given to an agent whom no agent envies. A complete allocation $A$ is $\alpha$-EF$k$X if $v_i(A_i)\ge\alpha\,v_i(A_j\setminus D)$ for all agents $i,j$ and every $D\subseteq A_j$ with $|D|=\min\{k,|A_j|\}$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 6, Conclusion, third paragraph

https://arxiv.org/pdf/2612.02868v1

Paper 6b2a254fc055d8e48efa9a53 / 3 / s6p3

SHA-256: 6e138cba9e3a9656870e4155ba87fe85ae40e856b172c07a79f16401132e11b5

Page 24, Section 6, Conclusion, third paragraph, fourth sentence, examples of Appendix B showing two sources of loss in the guarantees of the exact penalized Nash welfare search

The examples in Appendix B identify two sources of loss in the guarantees of the exact penalized Nash welfare search, one associated with untouched bundles and the other with touched bundles.
