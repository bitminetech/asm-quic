import Proofs.QuicConfirmRISCV64Point

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

theorem one_ori {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ORI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf execute
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_ITYPE,run_bind,r1,run_pure]
  erw [xregWrite _ dst writes _]
  rfl

structure Staged (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s 42
  base : HasWord s 10 (buffers a).state
  connPtr : HasWord s 9 (connection a)
  firstWord : getLocal (buffers a) (bytes a s) 0 = conn a
  scratch : Scratch s
  view : View (buffers a) (arena a s) (confirm (arena a a.initial) (index a))
  savedBase : HasWord s 18 (buffers a).state

def stageTrace (a : Invocation) : List Event :=
  let p := buffers a
  [event p 30 [(.read,connection a + 72,8)],
   event p 34,
   event p 38 [(.write,connection a + 72,8)]]

theorem stage_run (e : Loaded l a) (h : Pointed a s) :
    ∃ t, Steps (buffers a).entry (stageTrace a) s t ∧ Staged a t := by
  let p := buffers a
  have entry : p.entry = l.actualEntry := buffer_entry e
  have pc0 : At (a := a) l s 30 := ⟨by rw [← entry]; exact h.pc,h.fixed.1⟩
  have field : Field p (connection a + 72) (index a + 72) := Input.connField (mem := bytes a a.initial) (p := p) a.input 72 (by decide) (by decide)
  have scope0 : canRead p (connection a + 72) 8 := ⟨Or.inr (Or.inr (Or.inr rfl)),field.aligned e.geometry,Or.inl (field.area e.geometry)⟩
  have ob1 : observe (address l.actualEntry 30) 30 s = event p 30 [(.read,connection a + 72,8)] := by
    have val : s.regs.get? .x9 = some (connection a) := h.connPtr
    unfold event
    rw [entry]
    simp [observe,reg,val,localWord,slot]
  have r1 := one_load8 (src := 9) (dst := 5) e pc0 (by decide) (by decide) (by decide)
    (connection a) h.connPtr 72 rfl (connection a + 72) rfl scope0
  dsimp only at r1
  rw [prior_word h.view e field] at r1
  let s1 := regStep l.actualEntry 30 s 5 (RangesAdd.readWord (arena a a.initial) (index a + 72))
  have pc1 : At (a := a) l s1 34 := r1.2
  rw [ob1] at r1
  have w1_2 : HasWord s1 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have w1_9 : HasWord s1 9 (connection a) := regStep_keeps h.connPtr (by decide) (by decide) (by decide)
  have w1_10 : HasWord s1 10 (p.state) := regStep_keeps h.base (by decide) (by decide) (by decide)
  have w1_25 : HasWord s1 25 (reg a.initial .x25) := regStep_keeps h.fixed.2.1 (by decide) (by decide) (by decide)
  have w1_26 : HasWord s1 26 (reg a.initial .x26) := regStep_keeps h.fixed.2.2.1 (by decide) (by decide) (by decide)
  have w1_27 : HasWord s1 27 (reg a.initial .x27) := regStep_keeps h.fixed.2.2.2 (by decide) (by decide) (by decide)
  have w1_18 : HasWord s1 18 (p.state) := regStep_keeps h.savedBase (by decide) (by decide) (by decide)
  have w1_5 : HasWord s1 5 (RangesAdd.readWord (arena a a.initial) (index a + 72)) := word_set (by decide) _
  have r2 := one_ori (src := 5) (dst := 5) e pc1 (by decide) (by decide) (by decide)
    (RangesAdd.readWord (arena a a.initial) (index a + 72)) w1_5 8 rfl
  let s2 := regStep l.actualEntry 34 s1 5 (RangesAdd.readWord (arena a a.initial) (index a + 72) ||| 8)
  have pc2 : At (a := a) l s2 38 := r2.2
  have w2_2 : HasWord s2 2 (frame p) := regStep_keeps w1_2 (by decide) (by decide) (by decide)
  have w2_9 : HasWord s2 9 (connection a) := regStep_keeps w1_9 (by decide) (by decide) (by decide)
  have w2_10 : HasWord s2 10 (p.state) := regStep_keeps w1_10 (by decide) (by decide) (by decide)
  have w2_25 : HasWord s2 25 (reg a.initial .x25) := regStep_keeps w1_25 (by decide) (by decide) (by decide)
  have w2_26 : HasWord s2 26 (reg a.initial .x26) := regStep_keeps w1_26 (by decide) (by decide) (by decide)
  have w2_27 : HasWord s2 27 (reg a.initial .x27) := regStep_keeps w1_27 (by decide) (by decide) (by decide)
  have w2_18 : HasWord s2 18 (p.state) := regStep_keeps w1_18 (by decide) (by decide) (by decide)
  have w2_5 : HasWord s2 5 (RangesAdd.readWord (arena a a.initial) (index a + 72) ||| 8) := word_set (by decide) _
  have write3 : canWrite p (connection a + 72) 8 := ⟨Or.inr (Or.inr rfl),field.aligned e.geometry,Or.inl (field.area e.geometry)⟩
  have ob3 : observe (address l.actualEntry 38) 38 s2 = event p 38 [(.write,connection a + 72,8)] := by
    have val : s2.regs.get? .x9 = some (connection a) := w2_9
    unfold event
    rw [entry]
    simp [observe,reg,val,localWord,slot]
  have r3 := one_store8 (base := 9) (src := 5) e pc2 (by decide) (by decide) (by decide)
    (connection a) (RangesAdd.readWord (arena a a.initial) (index a + 72) ||| 8) (connection a + 72) w2_9 w2_5 72 rfl rfl write3 write3.2.1
  let s3 := storeStep l.actualEntry 38 s2 (a.physical (connection a + 72)) 8 ((RangesAdd.readWord (arena a a.initial) (index a + 72) ||| 8 : Address).setWidth (8*8))
  have pc3 : At (a := a) l s3 42 := r3.2
  rw [ob3] at r3
  have w3_2 : HasWord s3 2 (frame p) := store_keeps w2_2 (by decide) (by decide)
  have w3_9 : HasWord s3 9 (connection a) := store_keeps w2_9 (by decide) (by decide)
  have w3_10 : HasWord s3 10 (p.state) := store_keeps w2_10 (by decide) (by decide)
  have w3_25 : HasWord s3 25 (reg a.initial .x25) := store_keeps w2_25 (by decide) (by decide)
  have w3_26 : HasWord s3 26 (reg a.initial .x26) := store_keeps w2_26 (by decide) (by decide)
  have w3_27 : HasWord s3 27 (reg a.initial .x27) := store_keeps w2_27 (by decide) (by decide)
  have w3_18 : HasWord s3 18 (p.state) := store_keeps w2_18 (by decide) (by decide)
  have mem3 : bytes a s3 = written (bytes a s) (connection a + 72) (RangesAdd.readWord (arena a a.initial) (index a + 72) ||| 8) :=
    storeBytes (s := s2) e (field.valid e.geometry) write3 38 (RangesAdd.readWord (arena a a.initial) (index a + 72) ||| 8) rfl
  have fix3 : Fixed a s3 := ⟨pc3.frame,w3_25,w3_26,w3_27⟩
  obtain ⟨ctrl3,view3⟩ := Control.store (s := s) h.toControl e h.view field (RangesAdd.readWord (arena a a.initial) (index a + 72) ||| 8) mem3 w3_2 fix3
  have frame3 : MemoryFrame p.ram.Contains (bytes a s) (bytes a s3) := by
    rw [mem3]
    exact MemoryFrame.store _ _ _ (field.area e.geometry)
  have local3 : getLocal p (bytes a s3) 0 = conn a :=
    (frame3.stack e.geometry (d := 112) (by decide)).trans h.firstWord
  have path := ((r1.1.append r2.1).append r3.1)
  have route : Steps p.entry (stageTrace a) s s3 := by
    unfold stageTrace event
    dsimp only
    unfold event at path
    rw [entry] at path
    simp only [entry, buffer_entry e]
    exact path
  have hit : AtSite a s3 42 := by unfold AtSite; rw [buffer_entry e];exact pc3.pc
  refine ⟨s3,route,ctrl3,hit,w3_10,w3_9,local3,h.scratch.regStep.regStep.storeStep,?_,w3_18⟩
  rw [← confirm_flags]
  exact view3

end Quic.Confirm.Machine.RISCV64
