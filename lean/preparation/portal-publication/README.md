# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Circuit lower bounds for low automatic complexity over arbitrary alphabets (Chen et al., Question 5.1)

## Original statement

    Let $\Sigma$ be a finite alphabet with at least two letters. An $\varepsilon$-free nondeterministic finite automaton with a single initial state exactly accepts $w\in\Sigma^*$ if it accepts $w$ and rejects every other word of length $|w|$. It may have several accepting paths for $w$. Write $A_{Ne}(w)$ for the minimum number of states of such an automaton. For a rational $q$ with $0<q<\tfrac12$, let
    $$L_q=\{w\in\Sigma^*: A_{Ne}(w)<q|w|\}.$$
    
    Question 5.1 asks whether both lower bounds of Theorem 4.9 extend to arbitrary finite alphabets using the circuit definition in Definition 4.4. With the two encoding conventions below, the proposition to decide is that neither $L_q$ nor $\Sigma^*\setminus L_q$ is recognized in either model, for every such $\Sigma$, every such $q$ and every indicated injection.
    
    - **Boolean circuits.** For each fixed width $t$ and injection $e\colon\Sigma\hookrightarrow\{0,1\}^t$, use the $t$ bits of $e(a)$ as the block for a letter $a$. The gates are AND and XOR, with positive and negative input literals and Boolean constants.
    - **Prime-field circuits.** For each prime $p$ and injection $e\colon\Sigma\hookrightarrow\mathbb{F}_p$, use one field coordinate per letter. The gates are multiplication and addition in $\mathbb{F}_p$, with literals $X_i$ and $1-X_i$ and field constants. A nonzero output means acceptance.
    
    A recognizing family has a finite circuit for each word length, with depth and AND or multiplication fan-in bounded independently of length. XOR and addition fan-in and circuit size have no uniform bound. Each circuit must give the correct membership decision on every encoded word of its length. The Lean target also asserts that the state minimum is finite and attained for every word.

## Source or original work

    Joey Chen, Bjørn Kjos-Hanssen, Ivan Koswara, Linus Richter and Frank Stephan, Languages of Words of Low Automatic Complexity Are Hard to Compute, arXiv:2510.07696v1 (9 October 2025), DOI 10.48550/arXiv.2510.07696.

## Definitions and assumptions

    Word length counts letters of $\Sigma$ and includes length zero. Each injection is fixed across all lengths. Correctness is required on valid encodings, and the circuit family has no uniformity requirement.
