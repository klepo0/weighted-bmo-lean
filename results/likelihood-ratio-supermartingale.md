# Why $W^\lambda$ Is Connected to a Likelihood Ratio and $I_u(a)$

Notes on the heuristic in [weightedBMO.tex](../paper/src/weightedBMO.tex#L663) for the sharp tail bound of nondecreasing processes with the largest-jump normaliser.

---

## 1. $W^\lambda$ as a Discounted Likelihood Ratio in General

For any nonnegative adapted sequence $(\xi_k)$ with conditional means $b_k = \mathbb{E}_{k-1}[\xi_k]$ and $B_k = \sum_{j=1}^k b_j$, consider the supermartingale
$$W^\lambda_k = e^{-\lambda B_k}\prod_{j=1}^k (1 + \lambda\xi_j), \qquad \lambda > 0.$$

### The exact likelihood-ratio martingale
Normalising each factor $1 + \lambda\xi_k$ by its conditional expectation $1 + \lambda b_k$ gives
$$L^\lambda_k := \frac{1 + \lambda\xi_k}{1 + \lambda b_k}.$$
Since $L^\lambda_k > 0$ and $\mathbb{E}_{k-1}[L^\lambda_k] = 1$, the product
$$M^\lambda_k := \prod_{j=1}^k \frac{1 + \lambda\xi_j}{1 + \lambda b_j}$$
is an **exact nonnegative martingale** with $M^\lambda_0 = 1$. Hence $M^\lambda_k = \frac{d\mathbb{Q}^\lambda}{d\mathbb{P}}\big|_{\mathcal{F}_k}$ is literally the Radon–Nikodym derivative (likelihood ratio) of a tilted probability measure $\mathbb{Q}^\lambda$:
- At each step $k$, $\mathbb{Q}^\lambda$ reweights the conditional law of $\xi_k$ by $\frac{1+\lambda\xi_k}{1+\lambda b_k}$, shrinking mass at $\xi_k = 0$ by $\frac{1}{1+\lambda b_k}$ and boosting larger jumps linearly in $\xi_k$.
- In the two-point model ($\xi_k \in \{0, a\}$ with probability $b_k/a$ at $a$), the tilted jump probability is
  $$\mathbb{Q}^\lambda(\xi_k = a \mid \mathcal{F}_{k-1}) = \frac{b_k}{a}\frac{1+\lambda a}{1+\lambda b_k} \approx b_k\left(\frac{1}{a} + \lambda\right),$$
  which tilts the jump rate from $1/a$ to $1/a + \lambda$.

### Why $W^\lambda_k$ uses $e^{-\lambda b_k}$ instead of $\frac{1}{1+\lambda b_k}$
In general, individual $b_k$ are random; only their sum $B_n = \sum_{k=1}^n b_k \le 1$ is bounded. Replacing $\frac{1}{1+\lambda b_k}$ by $e^{-\lambda b_k}$ turns the product of normalisers into $e^{-\lambda B_k} \ge e^{-\lambda}$, which depends only on the total budget $B_k \le 1$.

Since $e^{-\lambda b_k} \le \frac{1}{1+\lambda b_k}$, we have
$$W^\lambda_k = M^\lambda_k \cdot \prod_{j=1}^k (1+\lambda b_j)e^{-\lambda b_j},$$
so $W^\lambda_k$ is the **exact likelihood-ratio martingale $M^\lambda_k$ multiplied by a predictable decreasing factor $\le 1$** (which is why $W^\lambda_k$ is a supermartingale). Whenever $b_k$ is small (such as $b_k = 1/n \to 0$ in the Poisson limit), $(1+\lambda b_k)e^{-\lambda b_k} = 1 - O(b_k^2)$ and the discount factor disappears.

### Continuous-time (Girsanov) picture
For a purely discontinuous nondecreasing process $S_t = \sum_{s\le t}\Delta S_s$ with predictable compensator $\nu(ds,dx)$ and $B_t = \int_0^t\int x\,\nu(ds,dx)$, tilting the jump intensity from $\nu(ds,dx)$ to $(1+\lambda x)\nu(ds,dx)$ has the **exact Girsanov likelihood ratio**
$$\frac{d\mathbb{Q}^\lambda}{d\mathbb{P}}\Big|_{\mathcal{F}_t} = \exp\!\left(-\lambda\int_0^t\int x\,\nu(ds,dx)\right)\prod_{s\le t}(1+\lambda\Delta S_s) = e^{-\lambda B_t}\prod_{s\le t}(1+\lambda\Delta S_s).$$
Thus in continuous time, $W^\lambda_t$ is literally the likelihood ratio for multiplying the jump intensity by $1+\lambda x$.

---

## 2. How Concavity Is Used and Why $1+\lambda\xi_k$ Is Canonical

Concavity enters in two complementary ways: it reduces *arbitrary* nonnegative increments to the two-point extreme case, and it singles out $1+\lambda x$ as the sharpest possible factor.

### How concavity reduces general paths to the two-point exponent $F_u(\lambda,a)$
In [`lem.supermart`](../paper/src/weightedBMO.tex#L825), suppose $S_k > u(1+J_k)$ and $J_k = a > 0$. Then every increment up to time $k$ satisfies $0 \le \xi_j \le a$. The function $f(x) := \log(1+\lambda x)$ is **concave** on $[0,a]$ with $f(0) = 0$. Writing each $\xi_j \in [0,a]$ as the convex combination $\xi_j = (1 - \frac{\xi_j}{a})\cdot 0 + \frac{\xi_j}{a}\cdot a$, concavity gives
$$\log(1+\lambda\xi_j) = f(\xi_j) \ge \left(1 - \frac{\xi_j}{a}\right)f(0) + \frac{\xi_j}{a}f(a) = \frac{\xi_j}{a}\log(1+\lambda a).$$
Summing over $j \le k$ and using $S_k = \sum_{j=1}^k \xi_j > u(1+a)$ together with $B_k \le 1$ yields
$$\log W^\lambda_k = \sum_{j=1}^k \log(1+\lambda\xi_j) - \lambda B_k \ge \frac{S_k}{a}\log(1+\lambda a) - \lambda > u\frac{1+a}{a}\log(1+\lambda a) - \lambda = F_u(\lambda,a).$$
Geometrically, concavity of $x \mapsto \log(1+\lambda x)$ means that for a fixed sum $S_k$ and maximum jump $a$, the product $\prod_{j\le k}(1+\lambda\xi_j)$ is **minimised** when every increment is pushed to the endpoints $\{0, a\}$—that is, on the two-point model.

### Why $1+\lambda\xi_k$ is extremal among concave choices
Suppose we tried to build a supermartingale $\prod_{j\le k} e^{-\lambda b_j}\phi(\lambda\xi_j)$ using another function $\phi : [0,\infty) \to (0,\infty)$ with $\phi(0)=1$:
- **Linearity / supermartingale requirement:** $\mathbb{E}_{k-1}[1+\lambda\xi_k] = 1+\lambda b_k$ depends only on the conditional mean $b_k$, whereas $\mathbb{E}_{k-1}[e^{\lambda\xi_k}]$ depends on the entire distribution (and may be infinite for unbounded $\xi_k$). More generally, if $\phi$ is concave with $\phi(0)=1$ and $\phi'(0) \le 1$, Jensen's inequality gives
  $$\mathbb{E}_{k-1}[\phi(\lambda\xi_k)] \le \phi(\lambda b_k) \le 1 + \lambda b_k \le e^{\lambda b_k},$$
  preserving the supermartingale property for *all* nonnegative $\xi_k$. (Conversely, superlinear growth would violate $\mathbb{E}_{k-1}[\phi(\lambda\xi_k)] \le e^{\lambda b_k}$ for heavy-tailed or large-jump two-point distributions.)
- **Extremality:** Every concave function $\phi$ with $\phi(0)=1$ and $\phi'(0)\le 1$ satisfies $\phi(x) \le 1+x$ for all $x \ge 0$. Hence $\phi(x) = 1+x$ is the **largest** such function—while $x \mapsto \log(1+\lambda x)$ remains concave—so it produces the tightest possible lower bound on $\log W^\lambda_k$.

---

## 3. Connection Between $F_u(\lambda,a)$ and $I_u(a)$ in the Two-Point Model

In the two-point model with jump size $a$ and $B_n=1$, let $N$ be the number of nonzero costs, so $S_n = aN$ and $W^\lambda_n = e^{-\lambda}(1+\lambda a)^N$. As $n \to \infty$, $N \sim \mathrm{Poisson}(\mu)$ with $\mu = 1/a$, and $W^\lambda_n$ is the likelihood ratio between $\mathbb{Q}=\mathrm{Poisson}(\mu')$ (with $\mu' = 1/a + \lambda$) and $\mathbb{P}=\mathrm{Poisson}(\mu)$.

- **Change of measure / Chernoff bound:** Setting $\theta = \log(1+\lambda a) > 0$ and $\Lambda(\theta) = \log\mathbb{E}[e^{\theta N}] = (e^\theta-1)/a = \lambda$, we have $W^\lambda_n = e^{\theta N - \Lambda(\theta)}$. On the barrier-crossing event $A = \{N \ge r\}$ with $r = u(1+a)/a$, $\log W^\lambda_n$ is strictly increasing in $N$, so its minimum on $A$ is at the boundary $N=r$:
  $$\inf_{N\ge r}\log W^\lambda_n = \theta r - \Lambda(\theta) = F_u(\lambda, a).$$
  The change-of-measure inequality
  $$\mathbb{P}(N\ge r) = \mathbb{E}_{\mathbb{Q}}\!\left[e^{-\theta N+\Lambda(\theta)}\mathbf{1}_{\{N\ge r\}}\right] \le e^{-(\theta r-\Lambda(\theta))}\mathbb{Q}(N\ge r) \le e^{-\theta r}\mathbb{E}[e^{\theta N}] = e^{-F_u(\lambda,a)}$$
  is precisely the Chernoff bound.

- **Sharpest tilt aligns the tilted mean with $r$:** Differentiating $F_u(\lambda,a)$ in $\lambda$ (since it is strictly concave in $\lambda$) gives
  $$\frac{\partial F_u}{\partial\lambda}(\lambda,a) = \frac{ra}{1+\lambda a} - 1 = \frac{r}{\mu'} - 1 = 0 \quad\Longleftrightarrow\quad \mu' = r$$
  (equivalently $\frac{d}{d\theta}(\theta r - \Lambda(\theta)) = r - \Lambda'(\theta) = r - \mathbb{E}_{\mathbb{Q}}[N] = 0$). At this optimal $\lambda = (u(1+a)-1)/a$, $N \approx r$ is typical under $\mathbb{Q}$, and $F_u(\lambda,a)$ equals the Poisson relative entropy $I_u(a) = \psi(u(1+a))/a$.
