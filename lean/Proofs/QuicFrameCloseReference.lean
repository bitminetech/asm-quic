import Reference.QuicFrameClose
import Reference.QuicV3

namespace Quic.FrameClose

open EthLib.Networking EthLib.Networking.Quic

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def selected (app : Bool) (stop : Nat) :
    Except UInt64 (List Word × Nat) → Option Word
  | .ok ([a,b,n], next) => if n.toNat ≤ stop - next then some (if app then b else a) else none
  | _ => none

theorem restLength {w r : List UInt8} {v : Varint}
    (h : Varint.decodeList w = .ok (v,r)) : r.length ≤ w.length := by
  cases w with
  | nil => simp [Varint.decodeList] at h
  | cons b bs =>
    simp only [Varint.decodeList] at h
    split at h
    · cases h
      simp
      omega
    · contradiction

def body (app : Bool) : Wire.Reader Frame.Frame := do
  let code ← Wire.varint
  let field ← Frame.optional (!app)
  return .connectionClose code field (← Wire.blob).toByteArray

theorem parser (app : Bool) : Frame.decodeBody (if app then 29 else 28) = body app := by
  cases app <;> rfl

theorem transport (w : List UInt8) (i : Nat) :
    selected false (i+w.length) (V3.reference i w) = peerCode false w := by
  unfold peerCode
  rw [parser]
  cases h₁ : Varint.decodeList w with
  | error e =>
    simp [V3.reference, V3.read, Vget.reference, h₁, selected, body,
      Wire.varint, StateT.bind, Bind.bind, Except.bind, Except.mapError]
  | ok p =>
    obtain ⟨a,x⟩ := p
    have hx := restLength h₁
    cases h₂ : Varint.decodeList x with
    | error e =>
      simp [V3.reference, V3.read, Vget.reference, h₁, h₂, selected, body,
        Frame.optional, Wire.varint, StateT.bind, Bind.bind, Except.bind, Except.mapError]
    | ok q =>
      obtain ⟨b,y⟩ := q
      have hy := restLength h₂
      cases h₃ : Varint.decodeList y with
      | error e =>
        simp [V3.reference, V3.read, Vget.reference, h₁, h₂, h₃, selected, body,
          Frame.optional, Wire.blob, Wire.varint, StateT.bind, Bind.bind, Except.bind, Except.mapError,
          Pure.pure, StateT.pure, Except.pure]
      | ok p =>
        obtain ⟨n,r⟩ := p
        have hr := restLength h₃
        have rest : i + w.length - (i + (w.length - x.length) + (x.length - y.length) +
            (y.length - r.length)) = r.length := by omega
        simp [V3.reference, V3.read, Vget.reference, h₁, h₂, h₃, selected, body,
          Frame.optional, Wire.blob, Wire.varint, Wire.bytes, Encoding.ByteReader.bytes,
          StateT.bind, Bind.bind, Except.bind, Except.mapError, Pure.pure, StateT.pure, Except.pure, rest]
        rw [Nat.mod_eq_of_lt (show n.val < 18446744073709551616 by omega)]
        by_cases h : n.val ≤ r.length
        · simp [Nat.min_eq_left h] <;> omega
        · simp [show min n.val r.length ≠ n.val by omega] <;> omega

theorem application (w : List UInt8) (i : Nat) :
    selected true (i+(29 :: w).length) (V3.reference i (29 :: w)) = peerCode true (29 :: w) := by
  have tag : Varint.decodeList (29 :: w) = .ok (⟨29, by decide⟩,w) := by rfl
  unfold peerCode
  rw [parser]
  cases h₁ : Varint.decodeList w with
  | error e =>
    simp [V3.reference, V3.read, Vget.reference, tag, h₁, selected, body,
      Wire.varint, StateT.bind, Bind.bind, Except.bind, Except.mapError]
  | ok p =>
    obtain ⟨a,x⟩ := p
    have hx := restLength h₁
    cases h₂ : Varint.decodeList x with
    | error e =>
      simp [V3.reference, V3.read, Vget.reference, tag, h₁, h₂, selected, body,
        Frame.optional, Wire.blob, Wire.varint, StateT.bind, Bind.bind, Except.bind, Except.mapError,
        Pure.pure, StateT.pure, Except.pure]
    | ok q =>
      obtain ⟨n,r⟩ := q
      have hr := restLength h₂
      simp [V3.reference, V3.read, Vget.reference, tag, h₁, h₂, selected, body,
        Frame.optional, Wire.blob, Wire.varint, Wire.bytes, Encoding.ByteReader.bytes,
        StateT.bind, Bind.bind, Except.bind, Except.mapError, Pure.pure, StateT.pure, Except.pure]
      rw [Nat.mod_eq_of_lt (show n.val < 18446744073709551616 by omega)]
      by_cases h : n.val ≤ r.length
      · simp [Nat.min_eq_left h] <;> omega
      · simp [show min n.val r.length ≠ n.val by omega] <;> omega

/-- The caller dispatches application close from its one-byte type.
    The complete transport body and both error codes remain unvalidated. -/
theorem decode (app : Bool) (wire : List UInt8) (first stop : Nat)
    (extent : first + wire.length = stop)
    (tag : app = true → ∃ tail, wire = 29 :: tail) :
    selected app stop (V3.reference first wire) = peerCode app wire := by
  subst stop
  cases app with
  | false => exact transport wire first
  | true =>
    obtain ⟨tail, rfl⟩ := tag rfl
    exact application tail first

theorem rejects (s : Snapshot) {app : Bool} {wire : List UInt8}
    (bad : peerCode app wire = none) : reference s app wire = (2,none) := by
  rw [reference, bad]; rfl

theorem accepts (s : Snapshot) {app : Bool} {wire : List UInt8} {code : Word}
    (ok : peerCode app wire = some code) :
    reference s app wire = (0,some ⟨2, (ConnDrain.reference s.state s.flags code s.now
      s.smooth s.variance s.maxDelay).2⟩) := by
  rw [reference, ok, receive]
  by_cases h : 4 ≤ s.state.toNat <;> simp [ConnDrain.reference, h] <;> rfl

end Quic.FrameClose
