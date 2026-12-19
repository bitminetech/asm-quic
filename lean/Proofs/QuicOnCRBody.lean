import Proofs.QuicOnCRFields

namespace Quic.OnCR
open Registered
open EthLib.Networking.Quic.Tls Wire
open Quic.HeapAlloc (Bytes)
open Quic.SigalgsOk (uint16 uint16_bound containsP256)

variable {b : Buffers} {r s : Bytes} {i z a v k n p d : Nat}

def blockBudget : Nat := 5000 * 4080 + 16

theorem walk_block {ctx xs : List UInt8}
    (agree : SameWire b r s) (start : b.first < b.stop) (cap : b.stop ≤ 4080)
    (room : extStart b r ≤ b.stop)
    (wire : Slice r (contextEnd b r) xs) (endAt : contextEnd b r + xs.length = b.stop) :
    Walk b r s (.length (contextEnd b r) (extStart b r) (if ctx.isEmpty then missing else illegal))
      (.publish (block ctx xs)) (blockBudget - 6) := by
  have front : extStart b r = contextEnd b r + 2 := rfl
  have stop : extEnd b r = extStart b r + pair r (contextEnd b r) := rfl
  have pub : ∀ j, contextEnd b r ≤ j → j < extStart b r → PublicByte b r j :=
    fun j lo up => ⟨by omega,.inr (.inl ⟨lo,up⟩)⟩
  have same := same_pair (i := contextEnd b r) agree (pub _ (by omega) (by omega))
    (pub _ (by omega) (by omega))
  let code := if ctx.isEmpty then missing else illegal
  have step := Hop.length (i := contextEnd b r) (b := b) (r := r) (s := s)
    (v := code) (a := extStart b r) (by omega) (by omega) ⟨room, rfl, same⟩
  match xs with
  | [] | [_] => simp at endAt; omega
  | hi::lo::rest =>
    simp only [List.length_cons] at endAt
    have sz := wire.atPair
    rw [block_size]
    by_cases good : uint16 hi lo ≤ rest.length
    case neg =>
      rw [if_pos (by omega)] at step
      rw [if_neg good]
      exact (step.thenHop .reject).bound (by decide)
    rw [if_neg (by omega)] at step
    rw [if_pos good]
    have fits : extEnd b r ≤ b.stop := by omega
    have ok := step.thenHop (.exactLen (by omega) (by omega))
    let t := decide (uint16 hi lo ≠ rest.length)
    have init : Walk b r s (.length (contextEnd b r) (extStart b r) code)
        (.loop (extStart b r) (extEnd b r) (extStart b r) (pending t ctx.isEmpty [])) 4 := by
      by_cases exactSize : uint16 hi lo = rest.length
      · rw [if_pos (by omega)] at ok
        have pend : pending t ctx.isEmpty [] = code := by
          cases h : ctx.isEmpty <;> simp [code, h, t, exactSize] <;> rfl
        rw [pend]
        exact (ok.thenHop .ready).bound (by decide)
      · rw [if_neg (by omega)] at ok
        have pend : pending t ctx.isEmpty [] = 1 := by simp [t, exactSize]; rfl
        rw [pend]
        exact (ok.thenHop .trailing).thenHop .ready
    have spec := walk_extensions t ctx.isEmpty agree fits cap (uint16 hi lo) []
      (.first start room fits) (.nil _) (wire.tail.tail.take (uint16 hi lo))
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
    exact (init.append spec).bound (by unfold blockBudget; rw [List.length_take]; omega)

theorem walk_context {c : UInt8} {xs : List UInt8}
    (agree : SameWire b r s) (start : b.first < b.stop) (cap : b.stop ≤ 4080)
    (wire : Slice r b.first (c::xs)) (endAt : b.first + (c::xs).length = b.stop) :
    Walk b r s .context (.publish (reference (c::xs))) (blockBudget - 1) := by
  have size : contextEnd b r = b.first+1+c.toNat := by
    simp [contextEnd, octet, wire.first]
  have front : extStart b r = contextEnd b r + 2 := rfl
  have read := Hop.context (b := b) (r := r) (s := s) (c := c.toNat)
    ⟨start,congrArg UInt8.toNat wire.first,congrArg UInt8.toNat
      ((agree _ ⟨start,.inl rfl⟩).symm.trans wire.first)⟩
  let ctx := xs.take c.toNat
  have step : Walk b r s .context
      (.size c.toNat (if c.toNat = 0 then missing else illegal)) 2 := by
    by_cases empty : c.toNat = 0
    · rw [if_pos empty] at read ⊢
      exact (Walk.step read).bound (by decide)
    · rw [if_neg empty] at read ⊢
      exact read.thenHop .badContext
  have byte : c.toNat < 256 := c.toBitVec.isLt
  have test := step.thenHop (.size (by omega) (by omega) (by omega))
  simp only [List.length_cons] at endAt
  rw [reference_context]
  by_cases truncated : b.stop < extStart b r
  · rw [if_pos (by omega)] at test
    have no : (if c.toNat ≤ xs.length then block (xs.take c.toNat) (xs.drop c.toNat)
        else malformed) = malformed := by
      split
      · have hn : (xs.drop c.toNat).length < 2 := by rw [List.length_drop]; omega
        generalize xs.drop c.toNat = tail at hn ⊢
        match tail with
        | [] | [_] => rfl
        | _::_::_ => simp only [List.length_cons] at hn; omega
      · rfl
    rw [no]
    exact (test.thenHop .reject).bound (by decide)
  rw [if_neg (by omega)] at test
  rw [if_pos (by omega)]
  have he : ctx.isEmpty = true ↔ c.toNat = 0 := by
    rw [List.isEmpty_iff_length_eq_zero, List.length_take]
    omega
  have rest : Slice r (contextEnd b r) (xs.drop c.toNat) := by
    rw [size]
    exact wire.tail.drop _
  have body := walk_block (ctx := ctx) agree start cap (by omega) rest
    (by rw [List.length_drop]; omega)
  simp only [he, front, size] at body
  exact (test.append body).bound (by decide)

theorem walk_body {xs : List UInt8} (agree : SameWire b r s)
    (cap : b.stop ≤ 4080) (wire : Slice r b.first xs)
    (endAt : b.first + xs.length = b.stop) :
    Walk b r s .start (.publish (reference xs)) blockBudget := by
  have first := Hop.start (b := b) (r := r) (s := s) (by omega) (by omega)
  cases xs with
  | nil =>
    simp only [List.length_nil] at endAt
    rw [if_pos (by omega)] at first
    exact (first.thenHop .reject).bound (by decide)
  | cons c xs =>
    simp only [List.length_cons] at endAt
    rw [if_neg (by omega)] at first
    exact ((Walk.step first).append (walk_context agree (by omega) cap wire endAt)).bound (by decide)

end Quic.OnCR
