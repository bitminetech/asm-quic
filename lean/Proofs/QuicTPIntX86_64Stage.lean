import Expected.QuicTPIntX86_64Stage
import Proofs.QuicTPIntX86_64WriterCall
import Proofs.QuicTPIntX86_64CopySetup
import Proofs.QuicTPIntX86_64Copy
import Proofs.QuicTPIntX86_64LeafFlags
import Expected.QuicTPIntX86_64ObservedStage
import Proofs.QuicTPIntX86_64CopyTrace

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

private theorem advance (base : Val) (i j : Nat) :
    address (address base i) j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem atFrame (sp : Val) (n i : Nat) :
    address (address sp n) i = address (sp - 8) (8+n+i) := by
  rw [advance]
  unfold address
  rw [Nat.add_assoc, BitVec.ofNat_add]
  bv_omega

private theorem distinctOffsets (sp : Val) (i j : Nat)
    (smallI : i < 2^64) (smallJ : j < 2^64) (different : i ≠ j) :
    address sp i ≠ address sp j := by
  intro h
  have h' := (BitVec.add_right_inj sp).mp h
  apply different
  have k := congrArg BitVec.toNat h'
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallI, Nat.mod_eq_of_lt smallJ] at k

private theorem widthBound (v : Val) : Quic.Vput.widthClass v ≤ 8 := by
  unfold Quic.Vput.widthClass
  repeat first | split | decide

private theorem afterSetupDest (m : Mem) (sp value dest resume : Val) :
    (writerSetupMem m sp value dest resume).readSize .q (sp+96) = dest := by
  let frame := sp - 8
  have z : sp - 8 = address frame 0 := by unfold frame address; bv_omega
  have a : sp+96 = address frame 104 := by unfold frame address; bv_omega
  simp only [writerSetupMem,writeWords,List.foldl]
  rw [a,z,readApart _ _ 104 0 _ (by decide) (by decide),read_write_word]

private theorem setupFrame (m : Mem) (sp value dest resume a : Val)
    (outside : ¬stageScratch sp a) :
    (writerSetupMem m sp value dest resume).read a = m.read a := by
  apply foldOutside
  intro p hp i hi eq
  apply outside
  have protect (off : Nat) (h : off+8 ≤ 40) (addr : p.1 = address (sp+64) off) :
      stageScratch sp a := by
    right
    refine ⟨off+i, by omega, ?_⟩
    rw [eq,addr,advance]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact protect 0 (by decide) (by simp [address])
  · exact protect 8 (by decide) (by unfold address; bv_omega)
  · exact protect 32 (by decide) (by unfold address; bv_omega)
  · exact Or.inl ⟨i,hi,eq⟩

private theorem outsideWriter (sp a : Val) (outside : ¬stageScratch sp a)
    (value : Val) : ∀ i < 8+Quic.Vput.widthClass value, a ≠ address (sp+80) i := by
  intro i hi h
  apply outside
  right
  refine ⟨16+i, ?_, ?_⟩
  · have := widthBound value
    omega
  · rw [h, ← advance]
    congr 1
    unfold address
    bv_omega

private theorem writerTraceDet (base : Val) {s a b : Cpu} (pcs : List Val)
    (one : Fetched base s pcs a) (two : Fetched base s pcs b) : a = b := by
  induction one with
  | done => cases two; rfl
  | @next s a i tail _ found _ ih =>
    cases two with
    | @next _ _ j _ _ other next =>
      rw [found] at other
      have eq : i = j := by cases other; rfl
      subst j
      exact ih next

private theorem stage_runs :
  ∀ base stage s (e : WriterCallEntry base stage s),
    let wire := Quic.Vput.encode (UInt64.ofBitVec s.regs.rsi) e.valueBound
    ∀ prior : Nat, prior+wire.length ≤ 24 →
      s.regs.rdi = address (s.regs.rsp+32) prior →
      s.flags.df = false →
      canonical (address base (writerSetupOffset stage+45)) = true →
      ∃ (initial ret start finish : Cpu) (trace : List Quic.Vput.X86_64.Observation),
        Fetched base s (writerSetupPCs base stage) initial ∧
        Quic.Vput.X86_64.Entry (writerBase base) initial ∧
        Quic.Vput.X86_64.final (writerBase base) initial = some (ret,trace) ∧
        Fetched base ret (copySetupPCs base stage) start ∧
        Fetched base start (List.replicate (wire.length+1) (address base (stageCopyAddress stage))) finish ∧
        ObservedStage base stage s finish wire.length trace ∧
        finish.rip = address base (stageCopyAddress stage+2) ∧ finish.ms = none ∧
        finish.flags.df = false ∧
        finish.regs.rsp = s.regs.rsp ∧ finish.regs.rdi = address (s.regs.rsp+32) (prior+wire.length) ∧
        finish.regs.r12 = s.regs.r12 ∧ finish.regs.r13 = s.regs.r13 ∧
        finish.regs.r14 = s.regs.r14 ∧ finish.regs.r15 = s.regs.r15 ∧
        (∀ i (h : i < wire.length), finish.mem.read (address s.regs.rdi i) = wire[i].toBitVec) ∧
        (∀ a, ¬ stageScratch s.regs.rsp a → (∀ i < wire.length, a ≠ address s.regs.rdi i) →
          finish.mem.read a = s.mem.read a) := by
  intro base stage s entry
  dsimp only
  intro prior room dst clear canon
  let sp := s.regs.rsp
  let wire := Quic.Vput.encode (UInt64.ofBitVec s.regs.rsi) entry.valueBound
  change prior+wire.length ≤ 24 at room
  let resume := address base (writerSetupOffset stage+39)
  let saved := writerSetupMem s.mem sp s.regs.rsi s.regs.rdi resume
  obtain ⟨a,b,events,setup,⟨pre,ran⟩,bpc,bLive,bRegs,bLen,bWire,bFrame⟩ :=
    writer_call_equal base stage s entry
  obtain ⟨a',setup',state⟩ :=
    writer_setup_equal base stage s entry.pc entry.live entry.image entry.codeStack entry.targetCanonical
  have aEq := (writerTraceDet base _ setup setup').trans state
  have aDf : a.flags.df = s.flags.df := by rw [aEq]
  have bDf : b.flags.df = false :=
    (leaf_direction_equal.2 _ _ _ _ _ ran).trans (aDf.trans clear)
  have bMemory (p : Val) (out : ¬stageScratch sp p) : b.mem.read p = s.mem.read p :=
    (bFrame p (outsideWriter sp p out s.regs.rsi)).trans (setupFrame _ _ _ _ _ _ out)
  have bImage : memoryImage base b.mem = bytes := by
    rw [← entry.image]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    apply bMemory
    rintro (⟨j,hj,eq⟩ | ⟨j,hj,eq⟩)
    · exact entry.codeStack i (List.mem_range.mp hi) j (by omega) eq
    · have slot := atFrame sp 64 j
      change address (sp+64) j = address (sp - 8) (8+64+j) at slot
      exact entry.codeStack i (List.mem_range.mp hi) _ (by omega) (eq.trans slot)
  have loadedDest : b.mem.readSize .q (sp+96) = s.regs.rdi := by
    have frame : b.mem.readSize .q (sp+96) = saved.readSize .q (sp+96) := by
      apply Mem.readN_congr
      intro i hi
      change i < 8 at hi
      apply bFrame
      intro j hj h
      have left := atFrame sp 96 i
      have right := atFrame sp 80 j
      change address (sp+96) i = _ at left
      change address (sp+80) j = _ at right
      have upper := widthBound s.regs.rsi
      exact distinctOffsets (sp - 8) _ _ (by omega) (by omega) (by omega) (left.symm.trans (h.trans right))
    exact frame.trans (afterSetupDest _ _ _ _ _)
  have bStatus : b.regs.rax = 0 := congrArg Regs.rax bRegs
  have stack := congrArg Regs.rsp bRegs
  have bsp : b.regs.rsp = sp := stack
  obtain ⟨c, prepared, cpc, cLive, cDf, cMem, cRegs⟩ :=
    copy_setup_equal base stage b bpc bLive bImage bStatus canon
  have cDst : c.regs.rdi = s.regs.rdi :=
    (congrArg Regs.rdi cRegs).trans ((congrArg (fun p : Val => b.mem.readSize .q (p+96)) bsp).trans loadedDest)
  have cSrc : c.regs.rsi = sp+88 :=
    (congrArg Regs.rsi cRegs).trans (congrArg (fun p : Val => p+88) bsp)
  have cCount : c.regs.rcx = BitVec.ofNat 64 wire.length :=
    (congrArg Regs.rcx cRegs).trans ((congrArg (fun p : Val => b.mem.readSize .q (p+80)) bsp).trans bLen)
  have dstSlot (j : Nat) : address c.regs.rdi j = address (sp - 8) (8+32+(prior+j)) := by
    rw [cDst,dst,advance]
    exact atFrame sp 32 (prior+j)
  have srcSlot (j : Nat) : address c.regs.rsi j = address (sp - 8) (8+88+j) := by
    rw [cSrc]
    exact atFrame sp 88 j
  have code : apart base 318 c.regs.rdi wire.length := by
    intro i hi j hj
    rw [dstSlot]
    exact entry.codeStack i hi _ (by omega)
  have src : apart c.regs.rsi wire.length c.regs.rdi wire.length := by
    intro i hi j hj
    rw [srcSlot,dstSlot]
    exact distinctOffsets (sp - 8) _ _ (by omega) (by omega) (by omega)
  have site : stageCopyAddress stage ∈ byteCopySites := by
    have bound := stage.isLt
    have cases : stage = 0 ∨ stage = 1 ∨ stage = 2 := by
      simp only [Fin.ext_iff]
      omega
    rcases cases with rfl | rfl | rfl <;> decide
  obtain ⟨t, copied, pc, live, flag, regs, result, frame⟩ :=
    byte_copy_equal base _ wire.length c site cpc cLive (cDf.trans bDf)
      (by rw [cMem,bImage]) (by omega) cCount code src
  refine ⟨a,b,c,t,events,setup,pre,ran,prepared,copied,?_,pc,live,(congrArg Flags.df flag).trans (cDf.trans bDf),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨i,setup',observedSetup⟩ :=
      writer_setup_trace_equal base stage s entry.pc entry.live entry.image entry.codeStack entry.targetCanonical
    cases writerTraceDet base _ setup setup'
    obtain ⟨j,copy',observedCopy⟩ :=
      copy_setup_trace_equal base stage b bpc bLive bImage bStatus canon
    cases writerTraceDet base _ prepared copy'
    have run := copy_trace_equal base _ wire.length c site cpc cLive (cDf.trans bDf)
      (by rw [cMem,bImage]) (by omega) cCount code t copied
    rw [cpc,cSrc,cDst] at run
    rw [bsp] at observedCopy
    exact ⟨a,b,c,observedSetup,ran,observedCopy,run⟩
  · rw [regs,cRegs,bRegs]
  · have pointer : t.regs.rdi = address c.regs.rdi wire.length := congrArg Regs.rdi regs
    rw [pointer,cDst,dst,advance]
  · rw [regs,cRegs,bRegs]
  · rw [regs,cRegs,bRegs]
  · rw [regs,cRegs,bRegs]
  · rw [regs,cRegs,bRegs]
  · intro i hi
    rw [← cDst,result _ hi,cSrc,cMem]
    have waddr : address (sp+88) i = Quic.Vput.wireAddress (sp+80) i := by
      unfold Quic.Vput.wireAddress address
      rw [BitVec.ofNat_add]
      bv_omega
    rw [waddr]
    exact bWire i hi
  · intro p out notCopy
    rw [frame _ (by rwa [cDst]), cMem]
    exact bMemory p out

theorem stage_equal : StageExpected := by
  intro base stage s e
  dsimp only
  intro prior room dst clear canon
  obtain ⟨a,b,c,t,es,setup,pre,ran,copy,loop,_,facts⟩ :=
    stage_runs base stage s e prior room dst clear canon
  exact ⟨a,b,c,t,es,setup,pre,ran,copy,loop,facts⟩

theorem observed_stage_equal : ObservedStageExpected := by
  intro base stage s e
  dsimp only
  intro prior room dst clear canon
  obtain ⟨a,b,c,t,es,_,_,_,_,_,observed,_⟩ :=
    stage_runs base stage s e prior room dst clear canon
  exact ⟨t,es,observed⟩

end Quic.TPInt.X86_64
