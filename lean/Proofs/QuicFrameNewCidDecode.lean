import Reference.QuicFrameNewCid

namespace Quic.FrameNewCid

open EthLib.Networking EthLib.Networking.Quic

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def body : Wire.Reader Frame.Frame := do
  let seq ← Wire.varint
  let prior ← Wire.varint
  let cid ← Packet.connectionId 255
  return .newConnectionId seq prior cid (← Wire.vector 16)

theorem body_eq : Frame.decodeBody 24 = body := by rfl

def finish (stop seq prior : Nat) (w : List UInt8) : Option Header :=
  match w with
  | [] => none
  | n :: rest =>
    let size := n.toNat
    if prior ≤ seq ∧ 1 ≤ size ∧ size ≤ 20 ∧ size + 16 ≤ rest.length then
      some ⟨seq,prior,rest.take size,(rest.drop size).take 16,stop - (rest.length - (size + 16))⟩
    else none

def decode (stop : Nat) (w : List UInt8) : Option Header :=
  match Varint.decodeList w with
  | .error _ => none
  | .ok (seq,tail) =>
    match Varint.decodeList tail with
    | .error _ => none
    | .ok (prior,rest) => finish stop seq.val prior.val rest

theorem parse_decode (stop : Nat) (w : List UInt8) : parse stop w = decode stop w := by
  unfold parse decode
  rw [body_eq]
  cases hs : Varint.decodeList w with
  | error e => simp [body,Wire.varint,hs,StateT.bind,Bind.bind,Except.bind,Except.mapError]
  | ok pair =>
    obtain ⟨seq,t⟩ := pair
    cases hp : Varint.decodeList t with
    | error e => simp [body,Wire.varint,hs,hp,StateT.bind,Bind.bind,Except.bind,Except.mapError]
    | ok pair =>
      obtain ⟨prior,rest⟩ := pair
      cases rest with
      | nil => simp [body,Wire.varint,hs,hp,Packet.connectionId,Wire.byte,StateT.bind,
          Bind.bind,Except.bind,Except.mapError,finish]
      | cons n r =>
        have le : n.toNat ≤ 255 := Nat.le_of_lt_succ n.toNat_lt
        simp [body,Wire.varint,hs,hp,Packet.connectionId,Wire.byte,Wire.require,
          Encoding.ByteReader.require,le,Wire.bytes,Encoding.ByteReader.bytes,
          Wire.vector,Encoding.ByteReader.vector,StateT.lift,EthLib.Base.exactArray,
          StateT.bind,Bind.bind,Except.bind,Except.mapError,StateT.pure,Pure.pure,Except.pure,finish]
        by_cases full : n.toNat + 16 ≤ r.length
        · have e : min n.toNat r.length = n.toNat := by omega
          have k : min 16 (r.length - n.toNat) = 16 := by omega
          simp [e,k,full,EthLib.Base.exactArray?,Frame.Frame.Valid,and_comm,and_left_comm]
        · have fail : min n.toNat r.length ≠ n.toNat ∨ min 16 (r.length - n.toNat) ≠ 16 := by omega
          rcases fail with a|b
          · simp [a,full]
          · by_cases e : min n.toNat r.length = n.toNat <;> simp [e,b,full]

theorem finish_spec {s x y : Nat} {w : List UInt8} {h : Header}
    (ok : finish s x y w = some h) :
    h.seq = x ∧ h.prior = y ∧ y ≤ x ∧
    1 ≤ h.cid.length ∧ h.cid.length ≤ 20 ∧ h.token.length = 16 ∧
    h.next = s - (w.length - (1 + h.cid.length + 16)) := by
  cases w with
  | nil => simp [finish] at ok
  | cons n r =>
    unfold finish at ok
    dsimp only at ok
    split at ok
    · cases ok
      simp only [List.length_take,List.length_drop,List.length_cons]
      refine ⟨True.intro,True.intro,?_⟩
      omega
    · contradiction

theorem parse_spec {s : Nat} {w : List UInt8} {h : Header}
    (ok : parse s w = some h) :
    h.seq < 2^62 ∧ h.prior ≤ h.seq ∧ 1 ≤ h.cid.length ∧ h.cid.length ≤ 20 ∧
    h.token.length = 16 ∧ (record h).length = 56 := by
  rw [parse_decode] at ok
  unfold decode at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  obtain ⟨ex,ey,order,lo,hi,token,_⟩ := finish_spec ok
  refine ⟨?_,by omega,lo,hi,token,?_⟩
  · rw [ex]
    exact Fin.isLt _
  · simp [record]
    omega

end Quic.FrameNewCid
