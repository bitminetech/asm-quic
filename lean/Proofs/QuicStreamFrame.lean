import Reference.QuicStreamFrame
import Proofs.QuicStreamReadReference
import Proofs.QuicVputReference

namespace Quic.StreamFrame

variable {q : Request} {md : Nat → StreamRead.Chunk} {data : Nat → UInt8}
  {p : Plan} {wire : List UInt8}

theorem header_length (q : Request) (h : representable q) (p : Plan) :
    (header q h p).length = overhead q h := by
  simp only [header,List.length_append,List.length_cons,List.length_nil,Vput.encode_loopBytes,
    Vput.loopBytes_length,Vput2.encode_bytes,overhead,← Vput.width_eq]
  omega

theorem read_fits (q : Request) (h : representable q) (room : overhead q h ≤ q.room) :
    StreamRead.destinationFits (readRequest q h (plan q h)) := by
  simp only [StreamRead.destinationFits,readRequest,plan]
  omega

theorem admitted_slot (ok : admitted q = true) : q.gate.referenceCount.toNat < AddRef.capacity := by
  simp [admitted,MayElicit.allowed] at ok
  exact ok.1.2

theorem sent (ok : reference q md data = .sent p wire) :
    admitted q = true ∧ ∃ h : representable q,
      p = plan q h ∧ (0 < p.count ∨ p.fin = true) ∧
      wire.length = overhead q h + p.count ∧ wire.length ≤ q.room ∧
      ∃ bytes, StreamRead.reference (readRequest q h p) q.queue md data = .copied bytes ∧
        wire = header q h p ++ bytes := by
  unfold reference at ok
  split at ok
  · contradiction
  next allow =>
    refine ⟨by simpa using allow,?_⟩
    split at ok
    · rename_i fit
      split at ok
      · contradiction
      next active =>
        split at ok
        · contradiction
        next enough =>
          dsimp only at ok
          split at ok
          · rename_i bytes read
            have len := StreamRead.copied_length _ _ _ _ read
            change bytes.length = (plan q fit).count at len
            cases ok
            refine ⟨fit,rfl,?_,?_,?_,bytes,read,rfl⟩
            · simp only [plan,Bool.and_eq_true,decide_eq_true_eq]
              cases flag : q.fin <;> simp [flag] at active ⊢ <;> omega
            · rw [List.length_append,header_length,len]
            · rw [List.length_append,header_length,len]
              simp only [plan]
              omega
          · contradiction
    · contradiction

theorem packet_slot (ok : reference q md data = .sent p wire) :
    q.gate.referenceCount.toNat < AddRef.capacity :=
  admitted_slot (sent ok).1

theorem packed (fit : representable q) (p : Plan) :
    (recovery q p).offsetLength.toNat = p.count * 2^48 + q.offset.toNat := by
  have lt : q.offset.toNat < 2^48 := fit
  have n := p.short
  change (q.offset.toBitVec ||| (BitVec.ofNat 64 p.count <<< 48)).toNat = _
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show p.count < 2^64 by omega),
      Nat.mod_eq_of_lt (show p.count * 2^48 < 2^64 by omega),Nat.or_comm]
  rw [Nat.mul_comm p.count]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 48) (a := p.count) lt).symm

theorem send_valid (ok : reference q md data = .sent p wire) :
    ∃ bytes, wire.length ≥ bytes.length ∧ bytes.length = p.count ∧
      ∃ off : EthLib.Networking.Quic.Varint, off.val = q.offset.toNat ∧
      (EthLib.Networking.Quic.Frame.Frame.stream ⟨q.id.toNat,q.idBound⟩
        (some off) true p.fin (List.toByteArray bytes)).Valid := by
  obtain ⟨_,fit,_,_,_,_,bytes,read,hdr⟩ := sent ok
  have len := StreamRead.copied_length _ _ _ _ read
  change bytes.length = p.count at len
  refine ⟨bytes,by rw [hdr,List.length_append];omega,len,
    ⟨q.offset.toNat,by unfold representable at fit;omega⟩,rfl,?_⟩
  rw [StreamRead.ethlibStreamSpan]
  simp only [List.size_toByteArray,StreamRead.streamLimit,len]
  have := p.short
  unfold representable at fit
  omega

theorem rollback {before : Nat → BitVec 8} (bad : (reference q md data).status ≠ 0) :
    (reference q md data).packet q before = before ∧ (reference q md data).report = (0,0) := by
  cases eq : reference q md data <;> simp [eq,Result.status,Result.packet,Result.report] at bad ⊢

theorem exact_fin (allow : admitted q = true) (fit : representable q) (fin : q.fin = true)
    (empty : q.count = 0) (room : q.room = overhead q fit) :
    reference q md data = .sent (plan q fit) (header q fit (plan q fit)) := by
  have zero : (plan q fit).count = 0 := by simp [plan,empty]
  have read := StreamRead.zero_copy _ q.queue md data (read_fits q fit (Nat.le_of_eq room.symm)) zero
  simp [reference,allow,fit,fin,empty,room,read]

end Quic.StreamFrame
