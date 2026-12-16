import Proofs.QuicDetectLossScanRead
import Expected.QuicRecordGoneResident

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

set_option maxHeartbeats 600000
set_option maxRecDepth 16000

variable {p : Buffers} {mem m arg : Bytes} {a : Input mem p}
variable {n : Nat} {slot : Expected.Slot}

theorem Stable.metadata (h : Stable a n m) (valid : a.x.space ≤ 2) (store : Storage a)
    (atSlot : a.x.occupied[n]? = some slot) (lost : retireSlot a.x slot = true) :
    let info := RecordGone.info m ⟨a.c,slot.offset,false⟩
    RecordGone.flag info 0 = true ∧ RecordGone.packetSpace info < 3 ∧ RecordGone.frameCount info ≤ 6 := by
  have data := h.packet valid store atSlot
  cases live : slot.live with
  | none => simp [retireSlot,live] at lost
  | some packet =>
    simp only [slotData,live] at data
    obtain ⟨flag,_,_,sp,lt,_,_,frames,bound⟩ := data
    have val : RecordGone.info m ⟨a.c,slot.offset,false⟩ = (readWord m (slot.offset+16)).toNat :=
      (StreamAdvance.wordNat _ _).symm
    dsimp only
    rw [val,← sp,← frames]
    exact ⟨flag,lt,bound⟩

theorem Stable.record_entry (h : Stable a n m) (valid : a.x.space ≤ 2) (store : Storage a)
    (atSlot : a.x.occupied[n]? = some slot) (lost : retireSlot a.x slot = true)
    (req : RecordGone.request arg = ⟨a.c,slot.offset,false⟩) (zero : RecordGone.readLE arg 16 8 = 0) :
    RecordGone.Entry m arg p.extent := by
  have ring := a.occupied valid atSlot
  have pos := (ring.slots atSlot).1
  have lt := (List.getElem?_eq_some_iff.mp atSlot).1
  have start := a.afterHeader
  have earlier (i : Nat) (hi : i+8 ≤ 928) :
      RecordGone.readLE m i 8 = (readWord (stateBytes mem p) i).toNat :=
    (StreamAdvance.wordNat m i).symm.trans (congrArg BitVec.toNat (h.field valid i (.inl (by omega))))
  have later (i : Nat) (hi : 2192 ≤ i) (lo : i ≤ 2216) :
      RecordGone.readLE m (a.c+i) 8 = (readWord (stateBytes mem p) (a.c+i)).toNat :=
    (StreamAdvance.wordNat m _).symm.trans (congrArg BitVec.toNat (h.field valid _ (by omega)))
  have base := (later 2192 (by decide) (by decide)).trans ring.base
  have cap := (later 2200 (by decide) (by decide)).trans ring.capacity
  have hd := (later 2208 (by decide) (by decide)).trans ring.head
  have count := (later 2216 (by decide) (by decide)).trans (a.data valid).count
  have live : RecordGone.readLE m (a.c+4) 4 = 1 := by
    refine Eq.trans ?_ a.live
    exact StreamDropRx.readLE_agree fun j hj => h.before valid _ (.inl (by omega))
  have inside : RecordGone.Inside p.extent slot.offset 128 := pos.symm ▸ (ring.slot_inside n).1
  unfold RecordGone.Entry
  rw [req]
  dsimp only
  rw [earlier 0 (by decide),earlier 912 (by decide),earlier 920 (by decide),base,cap,hd,count]
  exact ⟨a.size,a.header,a.table,a.full,a.index,live,ring.fits,inside,Nat.ne_of_gt ring.allocated,
    Nat.lt_of_le_of_lt (Nat.zero_le _) ring.first,ring.first,ring.count,⟨n,lt,pos⟩,.inl ring.afterTable,
    by omega,h.metadata valid store atSlot lost⟩

/-- The call's request area is filled by the caller. Its state is the actual
    machine arena at that point, including all preceding losses. -/
theorem retire_input (a : Input mem p) (valid : a.x.space ≤ 2) (store : Storage a)
    (b : RecordGone.Registered.Buffers) (st : b.state = p.state) (sz : b.extent = p.extent)
    (before : Bytes)
    (progress : Progress p.extent a.c a.x (stateBytes mem p) n (RecordGone.Registered.stateBytes before b))
    (atSlot : a.x.occupied[n]? = some slot) (lost : retireSlot a.x slot = true)
    (req : RecordGone.request (RecordGone.Registered.requestBytes before b) = ⟨a.c,slot.offset,false⟩)
    (zero : RecordGone.readLE (RecordGone.Registered.requestBytes before b) 16 8 = 0) :
    ∃ data : RecordGone.Registered.Input before b, RecordGone.Registered.Resident data := by
  have entry := (Progress.stable (a := a) progress valid).record_entry valid store atSlot lost req zero
  let handler := a.handler valid progress atSlot lost
  let data : RecordGone.Registered.Input before b :=
    ⟨by rw [sz];exact entry,fun prev index =>
      handler.frame req (sz ▸ prev) (by rw [req] at index;exact index) b st sz⟩
  refine ⟨data,?_⟩
  intro i freed u f prev index
  have atFrame : (RecordGone.frameCalls (RecordGone.Registered.stateBytes before b)
      ⟨a.c,slot.offset,false⟩)[i]? = some f := by rw [req] at index;exact index
  rw [req]
  exact handler.resident req (sz ▸ prev) atFrame b st sz

end Quic.DetectLoss.Registered
