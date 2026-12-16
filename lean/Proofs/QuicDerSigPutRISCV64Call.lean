import Proofs.RISCV64ResidentWord
import Proofs.QuicDerSigPutRISCV64Prologue
import Proofs.QuicDerSigPutRISCV64Translation
import Proofs.QuicDerSigPutRISCV64Lift

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntPut (address address_add address_zero callReturn contains_address region slice slice_ext)
open Quic.DerIntPut.RISCV64 (Guest reg view liveByte)
open Quic.Put24.Contract (Load)

abbrev GuestAt (g : Guest) (t : RAMMachine) : Guest := {g with machine := t}
abbrev continuation (second : Bool) : Nat := if second then 38 else 18

theorem subsequentFrame {g : Guest} {s t : RAMMachine} (initial : CallFrame g s)
    (hs1 : (s.regs.get? .x1).isSome) (hs2 : (s.regs.get? .x2).isSome)
    (fr : ResidentFrame g.footprint s t) : CallFrame g t := by
  have x1 := fr.1 .x1 (by simp [ScratchRegister])
  have x2 := fr.1 .x2 (by simp [ScratchRegister])
  exact initial.transport (fun q hq _ _ => fr.1 q hq) fr.2 fr.retains (x1 ▸ hs1) (x2 ▸ hs2)

theorem innerCoordinates {l a b : Load .linuxRV} (links : Linked l a b) (second : Bool) :
    let c := if second then b else a
    c.actualEntry = nestedEntry l ∧ callReturn c = address l.actualEntry (continuation second) ∧
      c.linkedEntry = Quic.DerIntPut.linkedEntry .linuxRV ∧ c.linkedCall ∈ Quic.DerIntPut.linkedCalls .linuxRV := by
  cases second
  · dsimp only [Bool.false_eq_true, if_false, continuation]
    refine ⟨links.firstEntry, ?_, ?_, ?_⟩
    · change callReturn a = address l.actualEntry 18
      rw [callReturn, links.firstCall]
      change address (address l.actualEntry 14) 4 = _
      rw [address_add]
    · change a.linkedEntry = Quic.DerIntPut.linkedEntry .linuxRV
      rw [links.firstIdentity.1]
      rfl
    · change a.linkedCall ∈ Quic.DerIntPut.linkedCalls .linuxRV
      rw [links.firstIdentity.2]
      decide
  · dsimp only [if_true, continuation]
    refine ⟨links.secondEntry, ?_, ?_, ?_⟩
    · change callReturn b = address l.actualEntry 38
      rw [callReturn, links.secondCall]
      change address (address l.actualEntry 34) 4 = _
      rw [address_add]
    · change b.linkedEntry = Quic.DerIntPut.linkedEntry .linuxRV
      rw [links.secondIdentity.1]
      rfl
    · change b.linkedCall ∈ Quic.DerIntPut.linkedCalls .linuxRV
      rw [links.secondIdentity.2]
      decide

theorem sameInput {l g t} (e : Loaded l g) (f : CallFrame g t) (off : Nat) (inside : off+32 ≤ 64) :
    slice (liveByte g t) (address (key l g).src off) 32 =
      slice (liveByte g g.machine) (address (key l g).src off) 32 := by
  apply slice_ext
  intro j hj
  rw [address_add]
  exact liveOfFrame f.2 _ (e.sourceProtected _ (by omega))

theorem nestedLoad {l a b : Load .linuxRV} {g : Guest} {t : RAMMachine} {second : Bool}
    (e : Loaded l g) (links : Linked l a b) (ready : NestedReady l.actualEntry (key l g) g t second) :
    let c := if second then b else a
    Quic.DerIntPut.RISCV64.Loaded c (GuestAt g t) ∧
      Quic.DerIntPut.RISCV64.key c (GuestAt g t) = integerKey .linuxRV (key l g) second (continuation second) := by
  dsimp only
  let p := key l g
  let c := if second then b else a
  let ret := continuation second
  let q := integerKey .linuxRV p second ret
  have ⟨ce, cr, ci, cc⟩ := innerCoordinates links second
  change c.actualEntry = nestedEntry l at ce
  change callReturn c = address l.actualEntry ret at cr
  have hs (q : Register) [Inhabited (RegisterType q)] (x : RegisterType q) (h : t.regs.get? q = some x) :
      reg t q = x := by simp [reg,h]
  have src := hs .x10 _ ready.src
  have dst := hs .x11 _ ready.dst
  have len := hs .x12 _ ready.written
  have sp := hs .x2 _ ready.sp
  have offFits : (if second then 32 else 0) + 32 ≤ 64 := by cases second <;> decide
  have same := sameInput e ready.active.frame (if second then 32 else 0) offFits
  have matchKey : Quic.DerIntPut.RISCV64.key c (GuestAt g t) = q := by
    change Quic.DerIntPut.Public.mk c.actualEntry (reg t .x10) (reg t .x11)
      (reg t .x12) (reg t .x2) (callReturn c)
      (Quic.DerIntPut.skipped (slice (liveByte g t) (reg t .x10) 32))
      (Quic.DerIntPut.padded (slice (liveByte g t) (reg t .x10) 32)) = q
    rw [ce, cr, src, dst, len, sp, same]
    cases second <;> simp only [q, integerKey, if_true, Bool.false_eq_true, if_false, address_zero] <;> rfl
  refine ⟨?_, matchKey⟩
  have cap : p.r.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2
  have alignedBase := stackBaseAligned e
  have geom := integerGeometry e.geometry cap second ret
    (by cases second <;> decide) (by omega)
  have atPC : t.regs.get? .PC = some c.actualEntry := by rw [ce]; exact ready.pc
  have link : t.regs.get? .x1 = some (callReturn c) := by rw [cr]; exact ready.link
  have present (r : Register) (hx : r ∈ [.x2,.x10,.x11,.x12,.x13,.x14,.x15,.x16]) :
      (t.regs.get? r).isSome := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact ready.active.x2
    · rw [ready.src]; rfl
    · rw [ready.dst]; rfl
    · rw [ready.written]; rfl
    · exact ready.scratch r (by simpa only [List.mem_cons, List.not_mem_nil, or_false])
  have keep {r : Register} {v : RegisterType r}
      (hScratch : ¬ ScratchRegister r) (h1 : r ≠ .x1) (h2 : r ≠ .x2)
      (h : g.machine.regs.get? r = some v) : t.regs.get? r = some v :=
    trackedReg ready.active.frame hScratch h1 h2 h
  have ⟨bits, mstatus, mprv⟩ := e.mstatus
  have mstatusT := keep (by simp [ScratchRegister]) (by decide) (by decide) mstatus
  have mode (u : RAMMachine) (agree : ControlsAgree t u) :
      ∃ m, (translationMode .User).run u = .ok m u := by
    obtain ⟨m, result⟩ := e.translationMode t ready.active.frame
    exact ⟨m, translationTransfer mstatusT
      ((agree .mstatus (by simp [ScratchRegister])).symm.trans mstatusT)
      (agree .satp (by simp [ScratchRegister])) result⟩
  have entry4 : c.actualEntry.toNat % 4 = 0 := by
    rw [ce]
    change (l.actualEntry - 96#64).toNat % 4 = 0
    have initial := e.entryAligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have return2 : (callReturn c).toNat % 2 = 0 := by
    rw [cr]
    have initial := e.entryAligned
    have ht : ret % 2 = 0 := by cases second <;> decide
    simp [address, BitVec.toNat_add]
    omega
  have returnIn : (region p.entry fetchBytes.length).Contains (callReturn c) := by
    rw [cr]
    exact contains_address e.geometry.codeValid.1 (by cases second <;> decide)
  have returnOut : ¬ (region c.actualEntry 84).Contains (callReturn c) := by
    rw [ce]
    exact fun h => e.geometry.wrapperInteger _ returnIn h
  have retExec : g.mapping.executable (callReturn c) := by
    rw [cr]
    exact e.continuationExecutable ret (by cases second <;> decide)
  have srcPreserve (i : Nat) (hi : i < 32) :
      g.footprint (g.physicalAt (address q.src i)).toNat := by
    change g.footprint (g.physicalAt (address (address p.src (if second then 32 else 0)) i)).toNat
    rw [address_add]
    exact e.sourceProtected _ (by omega)
  have sameFrame {u : RAMMachine} (f : ResidentFrame g.footprint t u) : CallFrame g u :=
    subsequentFrame ready.active.frame ready.active.x1 ready.active.x2 f
  have dstFits := (integerDestinationFits e.geometry cap second ret).2
  have cntFits := (integerCountFits e.geometry second ret).2
  have cntLoc : ∃ i < 6, q.written = address (p.stackBase .linuxRV) (8 * i) := by
    cases second
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
  have writable (addr : Address) (h : Quic.DerIntPut.RISCV64.Writable q addr) : Writable p addr :=
    h.elim (fun hd => .inl (dstFits _ hd)) (fun hw => .inr (.inr (cntFits _ hw)))
  refine {
    identity := ⟨ci, cc⟩
    geometry := matchKey.symm ▸ geom
    atPC := atPC
    atLink := link
    registers := present
    mode := keep (by simp [ScratchRegister]) (by decide) (by decide) e.mode
    mstatus := ⟨bits, mstatusT, mprv⟩
    translationMode := mode
    misa := keep (by simp [ScratchRegister]) (by decide) (by decide) e.misa
    supervisor := keep (by simp [ScratchRegister]) (by decide) (by decide) e.supervisor
    machineConfig := keep (by simp [ScratchRegister]) (by decide) (by decide) e.machineConfig
    entryAligned := entry4
    stackAligned := by rw [matchKey]; exact alignedBase
    returnAligned := return2
    returnExecutable := retExec
    returnOutside := returnOut
    code := ?_
    fetch := ?_
    sourceProtected := ?_
    sourceRead := ?_
    destinationWrite := ?_
    lengthWrite := ?_
    lengthPhysical := ?_
    outputUnprotected := ?_
    outputNoSynonym := ?_ }
  · intro i hi
    rw [ce]
    have code := e.integerCode i hi
    exact ⟨(liveOfFrame ready.active.frame.2 _ code.2).trans code.1, code.2⟩
  · intro u f j hj
    rw [ce]
    exact e.integerFetch u (sameFrame f) j hj
  · rw [matchKey]
    exact srcPreserve
  · intro u f i hi
    rw [matchKey]
    let a := address (address p.src (if second then 32 else 0)) i
    change OrdinaryRead (view g u) u a 1 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run u = .ok (.Virtaddr a) u
    simp only [a, address_add]
    exact e.sourceRead u (sameFrame f) ((if second then 32 else 0) + i) (by omega)
  · intro u f i hi
    rw [matchKey]
    let j := 2 + if second then p.r.bytes else 0
    change OrdinaryByteWrite u (address (address p.dst j) i) (g.physicalAt (address (address p.dst j) i))
    simp only [address_add]
    exact e.destinationWrite u (sameFrame f) (j + i) (by cases second <;> simp [j] <;> omega)
  · intro u f
    rw [matchKey]
    obtain ⟨i, hi, eq⟩ := cntLoc
    rw [eq]
    exact e.stackWrite u (sameFrame f) i hi
  · rw [matchKey]
    exact e.physicalWord _ (.inr cntLoc)
  · rw [matchKey]
    exact fun a ha => e.writableUnprotected a (writable a ha)
  · rw [matchKey]
    exact fun a ha => e.writableNoSynonym a (writable a ha)

end Quic.DerSigPut.RISCV64
