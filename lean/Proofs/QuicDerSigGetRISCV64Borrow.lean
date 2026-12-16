import Proofs.RISCV64ResidentWord
import Proofs.QuicDerSigGetRISCV64State

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

noncomputable section
namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntGet (Access address address_zero address_add region slice callReturn)
open Quic.DerIntGet.RISCV64 (reg)
open Quic.Put24.Contract (Load)

def frameAddress (p : Public) : Address := p.sp - 80

def liveWord (g : Invocation) (m : RAMMachine) (a : Address) : Address :=
  mappedBytes (view g m) a 8

structure Prepared (p : Public) (g : Invocation) (m : RAMMachine) (start slot : Nat) : Prop where
  input : m.regs.get? .x10 = some p.input
  stack : m.regs.get? .x2 = some (frameAddress p)
  bounds : m.regs.get? .x11 = some (frameAddress p)
  next : m.regs.get? .x12 = some (address (frameAddress p) 32)
  magnitude : m.regs.get? .x13 = some (address p.signature slot)
  count : (liveWord g m (frameAddress p)).toNat = p.count
  offset : (liveWord g m (address (frameAddress p) 8)).toNat = start
  nextCapacity : (liveWord g m (address (frameAddress p) 16)).toNat = 8
  magnitudeCapacity : (liveWord g m (address (frameAddress p) 24)).toNat = 32

structure RegisteredInteger : Prop where
  entry : integerEntry .linuxRV = Quic.DerIntGet.linkedEntry .linuxRV
  first : address (linkedEntry .linuxRV) 124 ∈ Quic.DerIntGet.linkedCalls .linuxRV
  second : address (linkedEntry .linuxRV) 160 ∈ Quic.DerIntGet.linkedCalls .linuxRV

theorem stackValid {p : Public} {ex : Extents} (h : Geometry .linuxRV 220 244 p ex) :
    (region (frameAddress p) 80).Valid := h.valid (p.stack .linuxRV) (by simp)

theorem stackByte {p : Public} {ex : Extents} (h : Geometry .linuxRV 220 244 p ex)
    {i : Nat} (hi : i < 80) : p.stackWritable.Contains (address (frameAddress p) i) :=
  Quic.DerIntGet.contains_of_index _ (stackValid h) hi

theorem stackWordAligned {l g} (h : Loaded l g) (i : Nat) :
    (address (frameAddress (key l g)) (8 * i)).toNat % 8 = 0 :=
  alignedAt (by
    unfold frameAddress
    rw [← Nat.mod_mod_of_dvd _ (by decide : (8 : Nat) ∣ 16), frameBaseAligned h.stackAligned])
    (by omega)

theorem liveOfFrame {g : Invocation} {s t : RAMMachine}
    (h : ∀ i, g.footprint i → s.mem[i]? = t.mem[i]?) (a : Address)
    (inside : g.footprint (g.physicalAt a).toNat) :
    liveByte g t a = liveByte g s a := by
  unfold liveByte
  rw [← h _ inside]

theorem inputOfFrame {l g s} (h : Loaded l g) (fr : CallFrame g s) :
    slice (liveByte g s) (key l g).input (key l g).count = (key l g).bytes := by
  change slice (liveByte g s) (key l g).input (key l g).count =
    slice (liveByte g g.machine) (key l g).input (key l g).count
  unfold slice
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact liveOfFrame fr.2 _ (h.inputProtected i
    (Nat.lt_of_lt_of_le (List.mem_range.mp hi) h.geometry.declared.1))

theorem preparedKey {l inner g s start slot} (h : Loaded l g) (link : Nested l inner (if slot = 0 then 124 else 160))
    (fr : CallFrame g s) (prep : Prepared (key l g) g s start slot) :
    Quic.DerIntGet.RISCV64.key inner (calleeGuest l g s) =
      integerPublic (key l g) (callReturn inner) start slot := by
  let p := key l g
  have atEntry := link.2.2.2.1
  have err := inputOfFrame h fr
  unfold Quic.DerIntGet.RISCV64.key integerPublic
  change (⟨inner.actualEntry, reg s .x10, reg s .x11, reg s .x12, reg s .x13, reg s .x2,
    callReturn inner, (liveWord g s (reg s .x11)).toNat,
    (liveWord g s (address (reg s .x11) 8)).toNat,
    (liveWord g s (address (reg s .x11) 16)).toNat,
    (liveWord g s (address (reg s .x11) 24)).toNat,
    slice (liveByte g s) (reg s .x10) (liveWord g s (reg s .x11)).toNat⟩ : Quic.DerIntGet.Public) = _
  have a10 : reg s .x10 = p.input := by rw [reg, prep.input]; rfl
  have a11 : reg s .x11 = frameAddress p := by rw [reg, prep.bounds]; rfl
  have a12 : reg s .x12 = address (frameAddress p) 32 := by rw [reg, prep.next]; rfl
  have a13 : reg s .x13 = address p.signature slot := by rw [reg, prep.magnitude]; rfl
  have a2 : reg s .x2 = frameAddress p := by rw [reg, prep.stack]; rfl
  rw [atEntry, a10, a11, a12, a13, a2, prep.count, prep.offset, prep.nextCapacity, prep.magnitudeCapacity, err]
  rfl

theorem extendedFrame {l g s t} (fr : CallFrame g s)
    (callee : ResidentFrame (calleeGuest l g s).footprint s t)
    (one : (s.regs.get? .x1).isSome) (two : (s.regs.get? .x2).isSome) :
    CallFrame g t :=
  fr.transport (fun q hs _ _ => callee.1 q hs) (fun i hi => callee.2 i (Or.inl hi)) callee.retains
    (by rw [← callee.1 .x1 (by simp [ScratchRegister])]; exact one)
    (by rw [← callee.1 .x2 (by simp [ScratchRegister])]; exact two)

theorem loadPreparedInteger {l inner g s start slot} (h : Loaded l g) (registration : RegisteredInteger)
    (nested : Nested l inner (if slot = 0 then 124 else 160))
    (which : slot = 0 ∨ slot = 32) (enough : 64 ≤ (key l g).signatureCapacity)
    (active : Active g s) (prep : Prepared (key l g) g s start slot)
    (pc : s.regs.get? .PC = some inner.actualEntry) (link : s.regs.get? .x1 = some (callReturn inner))
    (present : ∀ r ∈ [.x5, .x6, .x7, .x14, .x15, .x16], (s.regs.get? r).isSome) :
    Quic.DerIntGet.RISCV64.Loaded inner (calleeGuest l g s) := by
  let p := key l g
  let resume := (if slot = 0 then 124 else 160) + 4
  have ret : callReturn inner = address p.entry resume := by
    rw [callReturn, nested.2.2.2.2, address_add]
    rfl
  have resumeOK : resume = 128 ∨ resume = 164 := by rcases which with rfl | rfl <;> decide
  have qKey := preparedKey h nested active.frame prep
  have borrow := integerGeometry (start := start) h.geometry h.stackAligned enough which resumeOK ret
  have ident : inner.linkedEntry = Quic.DerIntGet.linkedEntry .linuxRV ∧
        inner.linkedCall ∈ Quic.DerIntGet.linkedCalls .linuxRV := by
    refine ⟨nested.1.trans registration.entry, ?_⟩
    rw [nested.2.2.1, h.linked.1]
    rcases which with rfl | rfl
    · exact registration.first
    · exact registration.second
  have atRegister : ∀ r ∈ [.x2, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16],
      (s.regs.get? r).isSome := by
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rw [prep.stack]; rfl
      | rw [prep.input]; rfl
      | rw [prep.bounds]; rfl
      | rw [prep.next]; rfl
      | rw [prep.magnitude]; rfl
      | exact present _ (by decide)
  have state := active.frame
  have getMstatus := state.keep .mstatus (by simp [ScratchRegister]) (by decide) (by decide)
  have getSatp := state.keep .satp (by simp [ScratchRegister]) (by decide) (by decide)
  obtain ⟨mstatus, startMstatus, modeBit⟩ := h.mstatus
  have sameMstatus := getMstatus.symm.trans startMstatus
  have translate m (frame : ControlsAgree s m) :
      ∃ mode, (LeanRV64D.Functions.translationMode .User).run m = .ok mode m := by
    obtain ⟨mode, ready⟩ := h.translationMode _ (activeStart h).frame
    have hm := frame .mstatus (by simp [ScratchRegister])
    have hs := frame .satp (by simp [ScratchRegister])
    exact ⟨mode, translationTransfer startMstatus (hm.symm.trans sameMstatus) (getSatp.trans hs) ready⟩
  have shiftedAligned : inner.actualEntry.toNat % 4 = 0 := by
    rw [nested.2.2.2.1, actualIntegerDistance h.linked]
    have original := h.entryAligned
    change (l.actualEntry - 256#64).toNat % 4 = 0
    simp [BitVec.toNat_sub]
    omega
  have returnAligned : (callReturn inner).toNat % 2 = 0 := by
    rw [ret]
    have original := h.entryAligned
    rcases resumeOK with eq | eq <;> rw [eq] <;> simp [p, key, address, BitVec.toNat_add] <;> omega
  let q := integerPublic p (callReturn inner) start slot
  have framed {m : RAMMachine} (prot : ResidentFrame (calleeGuest l g s).footprint s m) :
      CallFrame g m := extendedFrame state prot active.x1 active.x2
  have signatureExtent := Nat.le_trans enough h.geometry.declared.2.2
  have signatureFits : slot+32 ≤ g.extents.signature := by rcases which with rfl | rfl <;> omega
  have toOuter {a : Address} (w : Quic.DerIntGet.RISCV64.Writable q ⟨g.extents.input, 8, 32⟩ a) :
      Writable p g.extents a := by
    rcases w with onNext | onSig
    · exact Or.inr (Or.inr (containedAt (stackValid h.geometry) (by decide : 32 + 8 ≤ 80) (by decide) onNext))
    · exact Or.inr (Or.inl (containedAt (h.geometry.valid _ (by simp [p])) signatureFits (by decide) onSig))
  refine ⟨ident, qKey.symm ▸ borrow, pc, link, atRegister,
    trackedReg state (by simp [ScratchRegister]) (by decide) (by decide) h.mode,
    ⟨mstatus, sameMstatus, modeBit⟩, translate,
    trackedReg state (by simp [ScratchRegister]) (by decide) (by decide) h.misa,
    trackedReg state (by simp [ScratchRegister]) (by decide) (by decide) h.supervisor,
    trackedReg state (by simp [ScratchRegister]) (by decide) (by decide) h.machineConfig,
    shiftedAligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qKey]
    exact frameBaseAligned h.stackAligned
  · exact returnAligned
  · rw [ret]
    apply h.continuationExecutable
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using resumeOK
  · intro i hi
    rw [nested.2.2.2.1]
    obtain ⟨image, kept⟩ := h.integerCode i hi
    exact ⟨(liveOfFrame state.2 _ kept).trans image, Or.inl kept⟩
  · intro m prot j hj
    rw [nested.2.2.2.1]
    exact h.integerFetch m (framed prot) j hj
  · intro i hi
    rw [qKey]
    exact Or.inr ⟨i, hi, rfl⟩
  · intro m prot i hi
    rw [qKey]
    exact h.stackRead m (framed prot) i (by omega)
  · intro i hi
    rw [qKey]
    exact Or.inl (h.inputProtected i hi)
  · intro m prot i hi
    rw [qKey]
    change MappedRead g m (address p.input i) 1
    exact h.inputRead m (framed prot) i hi
  · intro m prot i hi
    rw [qKey]
    change OrdinaryByteWrite m (address (address p.signature slot) i) (g.physicalAt (address (address p.signature slot) i))
    rw [address_add]
    change i < 32 at hi
    exact h.signatureWrite m (framed prot) (slot + i) (by omega)
  · intro m prot _
    rw [qKey]
    exact h.stackWrite m (framed prot) 4 (by decide)
  · intro i _ hi
    rw [qKey]
    exact h.physicalWord _ (Or.inr ⟨4, by decide, rfl⟩) i hi
  · intro a writes
    rw [qKey] at writes
    intro kept
    rcases kept with old | ⟨i, hi, eq⟩
    · exact h.writableUnprotected a (toOuter writes) old
    · have pa : g.physicalAt a = g.physicalAt (address (frameAddress p) i) :=
        BitVec.eq_of_toNat_eq eq
      have same := h.writableNoSynonym a (toOuter writes) _ pa
      rw [same] at writes
      have disjoint := borrow.disjoint
      rcases writes with onNext | onSig
      · exact disjoint _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) _ onNext
          (Quic.DerIntGet.contains_of_index _ borrow.boundsValid hi)
      · exact disjoint _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (List.mem_cons_of_mem _ List.mem_cons_self) _ onSig
          (Quic.DerIntGet.contains_of_index _ borrow.boundsValid hi)
  · intro a writes b eq
    rw [qKey] at writes
    exact h.writableNoSynonym a (toOuter writes) b eq

end Quic.DerSigGet.RISCV64
