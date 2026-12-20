# Sharp unweighted John–Nirenberg radii and bounded VMO approximation

This note uses the unweighted two-stopping-time modulus of
[Stochastic processes with bounded and vanishing mean oscillation](https://arxiv.org/abs/2210.15736).
It is separate from the [weighted sharp-radius note](sharp-weighted-john-nirenberg-radius.md).
The results below concern real-valued continuous processes; no priority claim is made for the exact formulation.

For an adapted continuous process $V$ on $[0,T]$ under the usual conditions, set
$$
\rho_{s,t}(V)=\sup_{s\le S\le U\le t}
  \|\mathbb E[|V_U-V_S|\mid\mathcal F_S]\|_\infty,\qquad
\kappa(V)=\lim_{h\downarrow0}\sup_{t-s\le h}\rho_{s,t}(V).
$$
The first supremum is over stopping times, and $[V]_{\rm BMO}=\rho_{0,T}(V)$. Write $\mathbb E_s$ for conditional expectation. Define $a(V)$ as the supremum of the $\lambda>0$ for which
$$
\sup_{0\le s\le T}
  \left\|\mathbb E_s\exp\!\left(\lambda\sup_{s\le u\le T}|V_u-V_s|\right)\right\|_\infty<\infty.
$$

## 1. Sharp radius on continuous filtrations

If every bounded martingale has a continuous version, then every BMO process $V$ as above satisfies the exponential estimate whenever $\lambda\kappa(V)<\log 2$. The constant is optimal over this class, and equality need not suffice.

Fix a window $[s,t]$ and write $\rho=\rho_{s,t}(V)>0$; the case $\rho=0$ is trivial by continuity. Put $Y=V_t-V_s$, $p(x)=\mathbb P_s(Y>x)$, and $F(x)=\mathbb E_s(Y-x)_+$. For $x\ge 2\rho$, $p(x)\le 1/2$. Stop the continuous conditional-probability martingale for $\{Y>x\}$ at its first hit of $1/2$, capped at $t$, and let $H$ denote the hit event. The event $\{Y>x\}$ is contained in $H$, and optional sampling gives $\mathbb P_s(H)=2p(x)$. On $H$, $x$ is a conditional median of $Y$ at the stopping time $\sigma$. Its conditional mean absolute deviation is at most $\rho$, since a median minimizes this deviation and the BMO bound applies at center $V_\sigma-V_s$. It follows that
$$
2\rho p(x)\ \ge\ F(x)+\mathbb E_s[1_H(x-Y)_+].
$$
For $y<x$, $\mathbb P_s(H,Y\le y)\ge 2p(x)-p(y)$. Integrating this bound only over $[x-\rho,x]$ yields
$$
F(x)\le\int_{x-\rho}^x p(y)\,dy=F(x-\rho)-F(x).
$$
Thus one step of length $\rho$ halves the integrated tail. Since $F(x)\le\rho$ for $x\ge0$, iteration, and the same argument for $-V$, give uniform conditional exponential moments of $Y$ at every rate $b<(\log 2)/\rho$. For instance, $p(x+\rho)\le F(x)/\rho$, which converts the integrated-tail bound into a tail bound with a universal prefactor.

To pass to the local path maximum, take the continuous version of $M_u=\mathbb E_u V_t$ on $[s,t]$ (subtract $V_s$ throughout if needed for integrability). The conditional BMO bound and continuity give $|M_u-V_u|\le\rho$ simultaneously. Jensen and conditional Doob applied to the submartingales $\exp(\pm b(M_u-V_s))$ give an exponential tail with rate $b$; integrate it at any smaller rate. The bound is uniform on all windows with $\rho$ bounded strictly below $(\log 2)/\lambda$. Partition $[s,T]$ into short deterministic intervals, bound the full maximum by the sum of the local maxima, and condition backwards. The number of pieces is bounded uniformly in the deterministic restart $s$.

The filtration hypothesis is used at the median hit: the conditional probability must not overshoot $1/2$. Continuity of the sample paths of $V$ does not imply that property.

## 2. Sharpness: a Brownian drawdown example

Let $B$ be standard Brownian motion, $L_u=\sup_{w\le u}B_w$, $D=L-B$, and $\tau=\inf\{u:D_u=1\}$. For $v\ge1$ set $X_u=vL_{u\wedge\tau}-D_{u\wedge\tau}$. The [Brownian drawdown law](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/0178A40498392A777CE21FDBC5F853AA7/S0021900200120984a.pdf/on-the-frequency-of-drawdowns-for-brownian-motion-processes.pdf#page=5) gives $L_\tau\sim{\rm Exp}(1)$. Consequently the positive running maximum from zero is $vL_\tau$. From any restart before $\tau$, the future increase of $L$ is zero unless the old maximum is regained, and is exponential with mean one conditional on regaining it. Downward displacement of $X$ is at most one. Thus the restart critical exponent is $1/v$.

At a restart $\sigma<\tau$, put $r=1-D_\sigma$. The conditional probability of regaining the old maximum before $\tau$ is $r$ by gambler's ruin. On failure the terminal increment is $-r$; on success it has law $vE-r$ with $E\sim{\rm Exp}(1)$. The conditional absolute mean is therefore
$$
g_v(r)=r(1-v)+2vr e^{-r/v}, \qquad 0\le r\le1 .
$$
This is the worst conditional absolute mean over all later stopping times. In fact, $X=B^\tau+(v-1)L^\tau$, and after the restart the increasing term moves only when $X\ge X_\sigma$. Tanaka's formula makes $|X-X_\sigma|$ a submartingale after $\sigma$. The stopped processes are dominated in absolute value by an integrable multiple of $1+L_\tau$, so optional sampling up to the terminal value applies.

Take $v=1/\log 2$. The function $g_v$ is concave on $[0,1]$ with $g_v'(1)=0$ and $g_v(1)=1$. Put the process on $[0,1]$ with clock $u=t/(1-t)$ and use its eventual constant value at $t=1$. For any deterministic $s<1$, survival followed by a return to the running maximum after $s$ has positive probability. Starting at that return and ending at $1$ gives conditional absolute mean one. Thus $\rho_{s,1}=1$ for all $s<1$, $\kappa=1$, and $a=\log 2$. The moment at $\lambda=\log 2$ already diverges at the initial restart.

For continuous martingales, even on an arbitrary usual filtration, the sharp constant in this normalization is $2/e$. In the one-sided crossing argument, the increment between the two capped crossing times is centered, so its positive-part conditional mean is half its absolute conditional mean. The crossing factor on a window is therefore $\rho/(2b)$ for a level step $b>0$; optimizing gives $b=e\rho/2$ and rate $2/(e\rho)$. Apply this to each sign and partition into short windows as above. In the example with $v=1$, $\max_{r\in[0,1]}g_1(r)=2/e$ and $a=1$, giving equality in the radius. For continuous adapted processes on arbitrary filtrations, the bounds recorded here are only $1/e\le c_{\rm sharp}\le\log 2$.

## 3. Bounded approximation for unweighted VMO

This part works on an arbitrary usual filtration. Let $V$ be continuous and choose a deterministic partition $0=t_0<\cdots<t_n=T$ with $\rho_{t_i,t_{i+1}}\le r$. With $\operatorname{clip}_R(x)=(-R)\vee(x\wedge R)$ define
$$
B^R_t=\sum_i\operatorname{clip}_R(V_{t\wedge t_{i+1}}-V_{t\wedge t_i}).
$$
Then $|B^R_t|\le nR$. The residual map $x\mapsto x-\operatorname{clip}_R(x)$ is 1-Lipschitz and vanishes on $[-R,R]$. In an increment tested at $S\le U$, finished pieces before $S$ cancel. The piece containing $S$ contributes at most $r$ in conditional mean by the 1-Lipschitz property and the local BMO bound. For each later piece, condition at its left endpoint: the maximal residual is bounded by $(Z_i-R)_+$, where $Z_i$ is the maximal absolute increment on that piece. The conditional second-moment form of John–Nirenberg gives $\mathbb E_{t_i}Z_i^2\le Cr^2$, so each later contribution is at most $Cr^2/R$. Therefore
$$
[V-B^R]_{\rm BMO}\le r+Cnr^2/R.
$$
Letting $R\to\infty$ on the fixed partition and then sending the mesh to zero gives distance to bounded adapted processes at most $\kappa(V)$. If $V$ is VMO, the bounded approximants are themselves VMO: on intervals shorter than the minimum grid spacing the clipped increment involves at most two pieces; splitting at their boundary and conditioning there bounds the modulus by twice the original small-window modulus. Hence bounded VMO processes are dense in VMO in the process BMO seminorm.

Neither converse nor replacement by bounded martingales holds for general processes. The bounded Brownian martingale $M_t=\mathbb E_t[\operatorname{sgn}B_1]$ is not VMO, since $\mathbb E_s|M_1-M_s|=1-M_s^2$ has essential supremum one for every $0<s<1$. Conversely, the deterministic VMO process $V_t=t$ on $[0,1]$ has BMO distance at least one from bounded martingales, by its expected terminal increment.
