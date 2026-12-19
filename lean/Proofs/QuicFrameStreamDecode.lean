import Reference.QuicFrameStream

namespace Quic.FrameStream

open EthLib.Networking EthLib.Networking.Quic

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def body (off len fin : Bool) : Wire.Reader Frame.Frame := do
  let id ← Wire.varint
  let offset ← Frame.optional off
  let data ← if len then Wire.blob else Wire.remainder
  return .stream id offset len fin data.toByteArray

def bit (k d : Nat) := decide (k / d % 2 = 1)

theorem streamBody {k : Nat} (lo : 8 ≤ k) (hi : k < 16) :
    Frame.decodeBody k = body (bit k 4) (bit k 2) (bit k 1) := by
  have h : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst k <;> rfl

def field (present : Bool) (wire : List UInt8) : Option (Nat × List UInt8) :=
  if present then
    match Varint.decodeList wire with
    | .error _ => none
    | .ok (v,r) => some (v.val,r)
  else some (0,wire)

def finish (stop : Nat) (id : Varint) (offset : Nat) (len fin : Bool)
    (wire : List UInt8) : Option Header := do
  let (n,r) ← field len wire
  if n ≤ r.length then
    some ⟨id,offset,stop-r.length,if len then n else r.length,fin⟩
  else none

def fields (stop : Nat) (off len fin : Bool) (wire : List UInt8) : Option Header := do
  match Varint.decodeList wire with
  | .error _ => none
  | .ok (id,w) =>
    let (offset,r) ← field off w
    finish stop id offset len fin r

def project (stop : Nat) (parsed : Except Wire.Error (Frame.Frame × List UInt8)) : Option Header :=
  match parsed with
  | .ok (.stream id off _ fin data,rest) =>
    some ⟨id,(off.map Fin.val).getD 0,stop-rest.length-data.size,data.size,fin⟩
  | _ => none

def payload (id : Varint) (off : Option Varint) (len fin : Bool) : Wire.Reader Frame.Frame := do
  let data ← if len then Wire.blob else Wire.remainder
  return .stream id off len fin data.toByteArray

theorem checkPayload (stop : Nat) (id : Varint) (off : Option Varint) (len fin : Bool)
    (w : List UInt8) :
    project stop (payload id off len fin w) =
      finish stop id ((off.map Fin.val).getD 0) len fin w := by
  cases len
  · simp [payload,project,finish,field,Wire.remainder,StateT.bind,Bind.bind,
      Except.bind,Pure.pure,StateT.pure,Except.pure]
  cases h : Varint.decodeList w with
  | error e =>
    simp [payload,project,finish,field,Wire.blob,Wire.varint,h,StateT.bind,Bind.bind,
      Except.bind,Except.mapError]
  | ok p =>
    obtain ⟨n,r⟩ := p
    simp [payload,project,finish,field,Wire.blob,Wire.varint,h,Wire.bytes,Encoding.ByteReader.bytes,
      StateT.bind,Bind.bind,Except.bind,Except.mapError,Pure.pure,StateT.pure,Except.pure]
    by_cases fit : n.val ≤ r.length
    · simp [Nat.min_eq_left fit,fit] <;> omega
    · simp [show min n.val r.length ≠ n.val by omega,fit]

theorem bodyFields (stop : Nat) (off len fin : Bool) (wire : List UInt8) :
    project stop (body off len fin wire) = fields stop off len fin wire := by
  cases h : Varint.decodeList wire with
  | error e =>
    simp [body,fields,h,Wire.varint,StateT.bind,Bind.bind,Except.bind,Except.mapError,project]
  | ok p =>
    obtain ⟨id,w⟩ := p
    cases off
    · simpa [body,fields,h,Wire.varint,Frame.optional,field,StateT.bind,Bind.bind,
        Except.bind,Except.mapError,Pure.pure,StateT.pure,Except.pure,payload]
        using checkPayload stop id none len fin w
    cases g : Varint.decodeList w with
    | error e =>
      simp [body,fields,h,Wire.varint,Frame.optional,field,g,StateT.bind,Bind.bind,
        Except.bind,Except.mapError,project]
    | ok q =>
      obtain ⟨v,r⟩ := q
      simpa [body,fields,h,Wire.varint,Frame.optional,field,g,StateT.bind,Bind.bind,
        Except.bind,Except.mapError,Pure.pure,StateT.pure,Except.pure,payload]
        using checkPayload stop id (some v) len fin r

theorem decode {k : Nat} (lo : 8 ≤ k) (hi : k < 16) (stop : Nat) (wire : List UInt8) :
    parse stop k wire = fields stop (bit k 4) (bit k 2) (bit k 1) wire := by
  change project stop (Frame.decodeBody k wire) = _
  rw [streamBody lo hi,bodyFields]

end Quic.FrameStream
