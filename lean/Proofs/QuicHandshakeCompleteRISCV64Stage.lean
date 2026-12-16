import Proofs.QuicHandshakeCompleteRISCV64Point

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

def tlsPtr (a : Invocation) := (buffers a).state + RangesAdd.readWord (arena a a.initial) (index a + 2032)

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
  pc : AtSite a s 40
  base : HasWord s 10 (buffers a).state
  connPtr : HasWord s 9 (connection a)
  firstWord : getLocal (buffers a) (bytes a s) 0 = conn a
  scratch : Scratch s
  view : View (buffers a) (arena a s) (staged (arena a a.initial) (index a))

def stageTrace (a : Invocation) : List Event :=
  let p := buffers a
  [event p 28 [(.read,connection a + 2032,8)],
   event p 32,
   event p 34,
   event p 36 [(.write,tlsPtr a,8)]]

theorem stage_run (e : Loaded l a) (h : Pointed a s) :
    ∃ t, Steps (buffers a).entry (stageTrace a) s t ∧ Staged a t := by
  let p := buffers a
  have entry : p.entry = l.actualEntry := buffer_entry e
  have pc0 : At (a := a) l s 28 := ⟨by rw [← entry]; exact h.pc,h.fixed.1⟩
  have field : Field p (connection a + 2032) (index a + 2032) := Input.connField (mem := bytes a a.initial) (p := p) a.input 2032 (by decide) (by decide)
  have scope0 : canRead p (connection a + 2032) 8 := ⟨Or.inr (Or.inr (Or.inr rfl)),field.aligned e.geometry,Or.inl (field.area e.geometry)⟩
  have ob1 : observe (address l.actualEntry 28) 28 s = event p 28 [(.read,connection a + 2032,8)] := by
    have val : s.regs.get? .x9 = some (connection a) := h.connPtr
    unfold event
    rw [entry]
    simp [observe,reg,val,localWord,slot]
  have r1 := one_load8 (src := 9) (dst := 18) e pc0 (by decide) (by decide) (by decide)
    (connection a) h.connPtr 2032 rfl (connection a + 2032) rfl scope0
  dsimp only at r1
  rw [prior_word h.view e field] at r1
  let s1 := regStep l.actualEntry 28 s 18 (RangesAdd.readWord (arena a a.initial) (index a + 2032))
  have pc1 : At (a := a) l s1 32 := r1.2
  rw [ob1] at r1
  have w1_2 : HasWord s1 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have w1_9 : HasWord s1 9 (connection a) := regStep_keeps h.connPtr (by decide) (by decide) (by decide)
  have w1_10 : HasWord s1 10 (p.state) := regStep_keeps h.base (by decide) (by decide) (by decide)
  have w1_25 : HasWord s1 25 (reg a.initial .x25) := regStep_keeps h.fixed.2.1 (by decide) (by decide) (by decide)
  have w1_26 : HasWord s1 26 (reg a.initial .x26) := regStep_keeps h.fixed.2.2.1 (by decide) (by decide) (by decide)
  have w1_27 : HasWord s1 27 (reg a.initial .x27) := regStep_keeps h.fixed.2.2.2 (by decide) (by decide) (by decide)
  have w1_18 : HasWord s1 18 (RangesAdd.readWord (arena a a.initial) (index a + 2032)) := word_set (by decide) _
  have tls : Field p (tlsPtr a) (tlsOffset (arena a a.initial) (index a)) := tls_field (mem := bytes a a.initial) (p := p) a.input
  have r2 := one_add (lhs := 18) (rhs := 10) (dst := 18) e pc1 (by decide) (by decide) (by decide) (by decide)
    (RangesAdd.readWord (arena a a.initial) (index a + 2032)) p.state w1_18 w1_10 rfl
  dsimp only at r2
  rw [BitVec.add_comm (RangesAdd.readWord (arena a a.initial) (index a + 2032)) p.state] at r2
  let s2 := regStep l.actualEntry 32 s1 18 (tlsPtr a)
  have pc2 : At (a := a) l s2 34 := r2.2
  have w2_2 : HasWord s2 2 (frame p) := regStep_keeps w1_2 (by decide) (by decide) (by decide)
  have w2_9 : HasWord s2 9 (connection a) := regStep_keeps w1_9 (by decide) (by decide) (by decide)
  have w2_10 : HasWord s2 10 (p.state) := regStep_keeps w1_10 (by decide) (by decide) (by decide)
  have w2_25 : HasWord s2 25 (reg a.initial .x25) := regStep_keeps w1_25 (by decide) (by decide) (by decide)
  have w2_26 : HasWord s2 26 (reg a.initial .x26) := regStep_keeps w1_26 (by decide) (by decide) (by decide)
  have w2_27 : HasWord s2 27 (reg a.initial .x27) := regStep_keeps w1_27 (by decide) (by decide) (by decide)
  have w2_18 : HasWord s2 18 (tlsPtr a) := word_set (by decide) _
  have r3 := one_addi (src := 0) (dst := 5) e pc2 (by decide) (by decide) (by decide) 0 rfl 9 rfl
  let s3 := regStep l.actualEntry 34 s2 5 (9)
  have pc3 : At (a := a) l s3 36 := r3.2
  have w3_2 : HasWord s3 2 (frame p) := regStep_keeps w2_2 (by decide) (by decide) (by decide)
  have w3_9 : HasWord s3 9 (connection a) := regStep_keeps w2_9 (by decide) (by decide) (by decide)
  have w3_10 : HasWord s3 10 (p.state) := regStep_keeps w2_10 (by decide) (by decide) (by decide)
  have w3_25 : HasWord s3 25 (reg a.initial .x25) := regStep_keeps w2_25 (by decide) (by decide) (by decide)
  have w3_26 : HasWord s3 26 (reg a.initial .x26) := regStep_keeps w2_26 (by decide) (by decide) (by decide)
  have w3_27 : HasWord s3 27 (reg a.initial .x27) := regStep_keeps w2_27 (by decide) (by decide) (by decide)
  have w3_18 : HasWord s3 18 (tlsPtr a) := regStep_keeps w2_18 (by decide) (by decide) (by decide)
  have w3_5 : HasWord s3 5 (9) := word_set (by decide) _
  have write4 : canWrite p (tlsPtr a) 8 := ⟨Or.inr (Or.inr rfl),tls.aligned e.geometry,Or.inl (tls.area e.geometry)⟩
  have ob4 : observe (address l.actualEntry 36) 36 s3 = event p 36 [(.write,tlsPtr a,8)] := by
    have val : s3.regs.get? .x18 = some (tlsPtr a) := w3_18
    unfold event
    rw [entry]
    simp [observe,reg,val,localWord,slot]
  have r4 := one_store8 (base := 18) (src := 5) e pc3 (by decide) (by decide) (by decide)
    (tlsPtr a) (9) (tlsPtr a) w3_18 w3_5 0 rfl (by exact BitVec.add_zero _) write4 write4.2.1
  let s4 := storeStep l.actualEntry 36 s3 (a.physical (tlsPtr a)) 8 ((9 : Address).setWidth (8*8))
  have pc4 : At (a := a) l s4 40 := r4.2
  rw [ob4] at r4
  have w4_2 : HasWord s4 2 (frame p) := store_keeps w3_2 (by decide) (by decide)
  have w4_9 : HasWord s4 9 (connection a) := store_keeps w3_9 (by decide) (by decide)
  have w4_10 : HasWord s4 10 (p.state) := store_keeps w3_10 (by decide) (by decide)
  have w4_25 : HasWord s4 25 (reg a.initial .x25) := store_keeps w3_25 (by decide) (by decide)
  have w4_26 : HasWord s4 26 (reg a.initial .x26) := store_keeps w3_26 (by decide) (by decide)
  have w4_27 : HasWord s4 27 (reg a.initial .x27) := store_keeps w3_27 (by decide) (by decide)
  have mem4 : bytes a s4 = written (bytes a s) (tlsPtr a) (9) :=
    storeBytes (s := s3) e (tls.valid e.geometry) write4 36 (9) rfl
  have fix4 : Fixed a s4 := ⟨pc4.frame,w4_25,w4_26,w4_27⟩
  obtain ⟨ctrl4,view4⟩ := Control.store (s := s) h.toControl e h.view tls (9) mem4 w4_2 fix4
  have frame4 : MemoryFrame p.ram.Contains (bytes a s) (bytes a s4) := by
    rw [mem4]
    exact MemoryFrame.store _ _ _ (tls.area e.geometry)
  have local4 : getLocal p (bytes a s4) 0 = conn a :=
    (frame4.stack e.geometry (d := 112) (by decide)).trans h.firstWord
  have path := (((r1.1.append r2.1).append r3.1).append r4.1)
  have route : Steps p.entry (stageTrace a) s s4 := by
    unfold stageTrace event
    dsimp only
    unfold event at path
    rw [entry] at path
    simp only [entry, buffer_entry e]
    exact path
  have hit : AtSite a s4 40 := by unfold AtSite; rw [buffer_entry e];exact pc4.pc
  refine ⟨s4,route,ctrl4,hit,w4_10,w4_9,local4,h.scratch.regStep.regStep.regStep.storeStep,?_⟩
  rw [DiscardSpace.Registered.word_bytes] at view4
  exact view4

end Quic.HandshakeComplete.Machine.RISCV64
