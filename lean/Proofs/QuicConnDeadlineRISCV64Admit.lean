import Proofs.QuicPhaseStartRISCV64Prefix
import Proofs.QuicLookupRISCV64Memory
import Proofs.QuicConnDeadlineRISCV64Tick
import Proofs.QuicConnDeadlineGrants
noncomputable section
namespace Quic.ConnDeadline.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 4800000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.PhaseStart.RISCV64 (mapped_word_bit)
open Quic.WakeAt.RISCV64 (Context)
variable {j : Fin 8} {time prior : Address}

def initialized (c : Call) (s : RAMMachine) :=
  ∀ i, i < 8 → ∃ b, s.mem[(atByte (c.g.physical c.g.d.wake) i).toNat]? = some b

structure Ready (c : Call) (j : Fin 8) (time prior : Address) (s : RAMMachine) : Prop where
  st : stable c.g s
  pc : s.regs.get? .PC = some c.g.d.target
  sp : s.regs.get? .x2 = some c.g.d.base
  link : s.regs.get? .x1 = some (c.g.d.resume .linuxRV j)
  input : s.regs.get? .x10 = some (c.g.d.candidate .linuxRV j)
  output : s.regs.get? .x11 = some c.g.d.wake
  read : mappedBytes (mapping c.g s) (c.g.d.candidate .linuxRV j) 8 = time
  current : mappedBytes (mapping c.g s) c.g.d.wake 8 = prior
  defined : initialized c s

theorem wakeWritable (c : Call) : canWrite c.g c.g.d.wake :=
  ⟨c.grants.loans.alignment.2.2,.inr rfl⟩

theorem separate (c : Call) (i : Nat) (hi : i < 8) :
    ¬ frozen c.g (atByte (c.g.physical c.g.d.wake) i).toNat := by
  rw [← c.grants.writeLinear _ (wakeWritable c) i hi]
  rintro (bad|⟨v,hit,eq⟩)
  · exact c.grants.writesApart _ (wakeWritable c) i hi bad
  · have same := c.grants.writeInjective _ (wakeWritable c) v i hi (BitVec.eq_of_toNat_eq eq)
    exact c.grants.loans.output c.g.d.stack (by simp [Data.inputs]) _
      (member c.grants.loans.wake hi) (same.symm ▸ c.grants.loans.frameIn.sub hit)

theorem wakeBytes (r : Ready c j time prior s) (i : Nat) (hi : i < 8) :
    s.mem[(atByte (c.g.physical c.g.d.wake) i).toNat]? =
      some ((prior >>> (8 * i)).setWidth 8) := by
  obtain ⟨b,hb⟩ := r.defined i hi
  rw [hb,← r.current]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_setWidth,hk,decide_true,Bool.true_and,BitVec.getLsbD_ushiftRight]
  rw [mapped_word_bit _ _ _ _ _ hi hk]
  change b.getLsbD k = (mappedRead c.g.physical s (atByte c.g.d.wake i)).getLsbD k
  unfold mappedRead
  rw [c.grants.writeLinear _ (wakeWritable c) i hi,hb]
  rfl

theorem fixedTarget (c : Call) : c.g.d.target = 0x4c290 := by
  rw [← c.g.d.dest 0,(c.g.d.ch 0).entryIdentity,c.g.d.callee,
    (c.g.d.ch 0).elfFixed (by simp)]
  rfl

theorem fixedLink (c : Call) (j : Fin 8) :
    Sail.BitVec.access (c.g.d.resume .linuxRV j) 0 = 0#1 := by
  unfold Args.resume Args.branch
  rw [← c.g.d.pc,c.g.d.l.entryIdentity,c.g.d.origin,c.g.d.l.elfFixed (by simp)]
  revert j
  decide +kernel

noncomputable def context (r : Ready c j time prior s) : Context := by
  let d := c.g.d
  have h := c.grants.loans
  have a := (h.candidate j).1
  have valid := (h.candidate j).2.1
  have read := (h.candidate j).2.2.1
  have load := c.grants.loads s r.st _ _ ⟨rfl,a,.inl read⟩
  have out := c.grants.loads s r.st d.wake 8 ⟨rfl,h.alignment.2.2,.inr rfl⟩
  have control := c.grants.controls _ r.st
  have translate := c.grants.translation _ r.st
  refine {
    p := ⟨s,d.target,d.candidate .linuxRV j,d.wake,c.g.physical d.wake,time,prior,d.resume .linuxRV j⟩
    mapping := mapping c.g s
    footprint := frozen c.g
    scope := scope c.g
    platform := c.grants.ordinary _ r.st
    wakePlatform := c.grants.mutableLoad _ r.st
    wordPlatform := c.grants.protectedWrite _ r.st
    separate := separate c
    pc := r.pc
    inputReg := r.input
    outputReg := r.output
    linkReg := r.link
    stack := d.base
    stackReg := r.sp
    stackAligned := h.base
    targetAligned := fixedLink c j
    misa := control.1
    supervisor := control.2.1
    machine := control.2.2.1
    privilege := control.2.2.2.1
    mstatus := ?_
    mode := ?_
    inputAligned := a
    outputAligned := h.alignment.2.2
    inputExtent := valid
    outputExtent := h.wake
    codeExtent := h.childValid
    inputReadable := fun _ hi => h.candidateRead j hi
    codeExecutable := fun i hi => h.exec (r := d.child) (by simp [Data.texts,d])
      (member h.childValid (i := i) hi)
    outputInput := (h.candidate j).2.2.2
    outputCode := (h.text d.child (by simp [Data.texts,d])).2.2.1
    codeAligned := ?_
    codeScope := ?_
    code := c.grants.childFetch s r.st
    loadScope := ⟨rfl,j,rfl⟩
    load := load.1
    unmasked := load.2.1
    time := r.read.symm
    wakeReadable := fun i hi => (h.reads d.output (by simp [d]) _ (member h.wake (i := i) hi)).1
    wakeLoad := out.1
    wakeUnmasked := out.2.1
    wake := r.current.symm
    wakeBytes := wakeBytes r
    output := c.grants.stores s r.st _ (wakeWritable c) }
  · obtain ⟨status,_,hs,hp,_⟩ := translate
    exact ⟨status,hs,hp⟩
  · obtain ⟨_,mode,_,_,hm⟩ := translate
    exact ⟨mode,hm⟩
  · change ∀ i ∈ WakeAt.RISCV64.offsets, Sail.BitVec.access (atByte c.g.d.target i) 0 = 0#1
    rw [fixedTarget]
    intro i hi
    have ok : WakeAt.RISCV64.offsets.all (fun k =>
        decide (Sail.BitVec.access (atByte 0x4c290 k) 0 = 0#1)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp ok i hi)
  · intro i hi
    exact ⟨⟨i,hi,.inl rfl,.inr rfl⟩,⟨i,hi,.inl rfl,.inl rfl⟩,⟨i,hi,.inr rfl,.inl rfl⟩⟩

theorem loaded (c : Call) (st : stable c.g s) : Loaded c.g.d (mapping c.g s).byteAt := by
  have same {r : Region} (m : r ∈ c.g.d.texts) {bs : List UInt8}
      (size : bs.length = r.size) (bytes : Holds (mapping c.g c.g.s).byteAt r.base bs) :
      Holds (mapping c.g s).byteAt r.base bs := by
    intro i hi
    have hit := member (i := i) (c.grants.loans.text r m).1 (size ▸ hi)
    have kept := st.2 _ (c.grants.code r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) _ hit)
    exact (congrArg (fun x : Option (BitVec 8) => x.getD 0) kept.symm).trans (bytes i hi)
  exact ⟨same (r := c.g.d.incoming) (by simp [Data.texts]) rfl c.grants.image.setup,
    same (r := c.g.d.code) (by simp [Data.texts]) rfl c.grants.image.body,
    same (r := c.g.d.child) (by simp [Data.texts]) rfl c.grants.image.wake⟩

theorem entered (r : Ready c j time prior s) :
    ∃ t, Invocation wake c.g.d j time prior ⟨context r,s⟩ t := by
  apply invoke wake wakeEqual
  · refine ⟨rfl,(c.g.d.dest j).symm,?_,?_,?_⟩
    · change c.g.d.target.toNat % 4 = 0
      rw [fixedTarget]
      decide
    · rw [nestedCall]; rfl
    · exact c.grants.loans.linked j (loaded c r.st) _ (c.grants.loans.linkExec j)
  · change WakeAt.Registered.Public.mk _ _ _ _ _ _ _ = _
    rw [c.g.d.dest,nestedCall]
    rfl

end Quic.ConnDeadline.RVBody
