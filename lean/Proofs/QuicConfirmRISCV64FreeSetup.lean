import Proofs.QuicConfirmRISCV64FreeReturn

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

set_option maxHeartbeats 560000

structure Dropped (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s 52
  connPtr : HasWord s 9 (connection a)
  savedBase : HasWord s 18 (buffers a).state

theorem Submitted.resumed (h : Submitted a s) {z : DiscardPlacement d}
    {log : DiscardSpace.Machine.RISCV64.History}
    (eff : DiscardEffect a z a.input.toLoan s log t) : Dropped a t := by
  obtain ⟨i,y,heap,ready,done⟩ := eff.trace
  have r := done.abi
  refine ⟨eff.back,eff.pc,?_,?_⟩
  · exact (r.regs .x9 (by simp [DiscardSpace.Machine.RISCV64.scratchReg])).symm.trans
      (show s.regs.get? .x9 = some _ from h.connPtr)
  · exact (r.regs .x18 (by simp [DiscardSpace.Machine.RISCV64.scratchReg])).symm.trans
      (show s.regs.get? .x18 = some _ from h.savedBase)

def tlsValue (a : Invocation) (s : RAMMachine) := RangesAdd.readWord (arena a s) (index a+2032)

theorem tlsField (a : Invocation) : Field (buffers a) (connection a+2032) (index a+2032) :=
  Input.connField (mem := bytes a a.initial) (p := buffers a) a.input 2032 (by decide) (by decide)

theorem freeValue (e : Loaded l a) (s : RAMMachine) :
    freePayload a s = (getLocal (buffers a) (bytes a s) 0).toNat := by
  let p := buffers a
  have slotEq : p.freeArg .linuxRV = localWord p 0 := by rfl
  unfold freePayload
  rw [show (buffers a).freeArg .linuxRV = _ from slotEq]
  exact (StreamAdvance.wordNat (bytes a s) (localWord p 0).toNat).symm

theorem free_launch (e : Loaded l a) (h : Control a s) (pc : AtSite a s 62)
    (ptr : HasWord s 9 (connection a)) (base : HasWord s 10 (buffers a).state)
    (arg : HasWord s 11 ((buffers a).freeArg .linuxRV)) :
    let p := buffers a
    let t := launch p .tls s
    Steps p.entry [callEvent p .tls] s t ∧ FreeStart a t ∧ bytes a t = bytes a s := by
  intro p t
  obtain ⟨path,arrived,f⟩ := launch_run e h.fixed.1 .tls pc (dest_aligned e .tls)
  refine ⟨path,⟨arrived,launch_word p .tls h.sp (by decide) (by decide) (by decide),?_,
    ⟨f,launch_word p .tls h.fixed.2.1 (by decide) (by decide) (by decide),
    launch_word p .tls h.fixed.2.2.1 (by decide) (by decide) (by decide),
    launch_word p .tls h.fixed.2.2.2 (by decide) (by decide) (by decide)⟩,h.saved,h.writes,
    launch_word p .tls ptr (by decide) (by decide) (by decide),
    launch_word p .tls base (by decide) (by decide) (by decide),
    launch_word p .tls arg (by decide) (by decide) (by decide)⟩,bytes_mem_congr rfl⟩
  change t.regs.get? .x1 = some (linkPC p .tls)
  unfold t launch callStep
  rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC),read_put]
  rfl

def freeOps (a : Invocation) : List Event :=
  let p := buffers a
  [event p 52 [(.read,connection a + 2032,8)], event p 56 [(.write,localWord p 0,8)], event p 58, event p 60]

def freeTrace (a : Invocation) := freeOps a ++ [callEvent (buffers a) .tls]

theorem free_run (e : Loaded l a) (h : Dropped a s) :
    ∃ t, Steps (buffers a).entry (freeTrace a) s t ∧ FreeStart a t ∧
      View (buffers a) (arena a t) (arena a s) ∧
      freePayload a t = DropSpaceRecords.readWord (arena a s) (index a+2032) := by
  let p := buffers a
  have entry : p.entry = l.actualEntry := buffer_entry e
  have pc0 : At (a := a) l s 52 := ⟨by rw [← entry]; exact h.pc,h.fixed.1⟩
  have eq := prior_word (s := s) (orig := arena a s) (fun _ _ => rfl) e (tlsField a)
  have scope0 : canRead p (connection a + 2032) 8 := ⟨Or.inr (Or.inr (Or.inr rfl)),(tlsField a).aligned e.geometry,Or.inl ((tlsField a).area e.geometry)⟩
  have ob1 : observe (address l.actualEntry 52) 52 s = event p 52 [(.read,connection a + 2032,8)] := by
    have val : s.regs.get? .x9 = some (connection a) := h.connPtr
    unfold event
    rw [entry]
    simp [observe,reg,val,localWord,slot]
  have r1 := one_load8 (src := 9) (dst := 10) e pc0 (by decide) (by decide) (by decide)
    (connection a) h.connPtr 2032 rfl (connection a + 2032) rfl scope0
  dsimp only at r1
  rw [eq] at r1
  let s1 := regStep l.actualEntry 52 s 10 (tlsValue a s)
  have pc1 : At (a := a) l s1 56 := r1.2
  rw [ob1] at r1
  have w1_2 : HasWord s1 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have w1_9 : HasWord s1 9 (connection a) := regStep_keeps h.connPtr (by decide) (by decide) (by decide)
  have w1_25 : HasWord s1 25 (reg a.initial .x25) := regStep_keeps h.fixed.2.1 (by decide) (by decide) (by decide)
  have w1_26 : HasWord s1 26 (reg a.initial .x26) := regStep_keeps h.fixed.2.2.1 (by decide) (by decide) (by decide)
  have w1_27 : HasWord s1 27 (reg a.initial .x27) := regStep_keeps h.fixed.2.2.2 (by decide) (by decide) (by decide)
  have w1_18 : HasWord s1 18 (p.state) := regStep_keeps h.savedBase (by decide) (by decide) (by decide)
  have w1_10 : HasWord s1 10 (tlsValue a s) := word_set (by decide) _
  have scope := (stackScope e 112 (by decide) (by decide)).2
  have ob2 : observe (address l.actualEntry 56) 56 s1 = event p 56 [(.write,localWord p 0,8)] := by
    have val : s1.regs.get? .x2 = some (frame p) := w1_2
    unfold event
    rw [entry]
    simp [observe,reg,val,localWord,slot]
  have r2 := one_store8 (base := 2) (src := 10) e pc1 (by decide) (by decide) (by decide)
    (frame p) (tlsValue a s) (localWord p 0) w1_2 w1_10 112 rfl rfl scope scope.2.1
  let s2 := storeStep l.actualEntry 56 s1 (a.physical (localWord p 0)) 8 ((tlsValue a s : Address).setWidth (8*8))
  have pc2 : At (a := a) l s2 58 := r2.2
  rw [ob2] at r2
  have w2_2 : HasWord s2 2 (frame p) := store_keeps w1_2 (by decide) (by decide)
  have w2_9 : HasWord s2 9 (connection a) := store_keeps w1_9 (by decide) (by decide)
  have w2_25 : HasWord s2 25 (reg a.initial .x25) := store_keeps w1_25 (by decide) (by decide)
  have w2_26 : HasWord s2 26 (reg a.initial .x26) := store_keeps w1_26 (by decide) (by decide)
  have w2_27 : HasWord s2 27 (reg a.initial .x27) := store_keeps w1_27 (by decide) (by decide)
  have w2_18 : HasWord s2 18 (p.state) := store_keeps w1_18 (by decide) (by decide)
  have r3 := one_addi (src := 2) (dst := 11) e pc2 (by decide) (by decide) (by decide) (frame p) w2_2 112 rfl
  let s3 := regStep l.actualEntry 58 s2 11 (localWord p 0)
  have pc3 : At (a := a) l s3 60 := r3.2
  have w3_2 : HasWord s3 2 (frame p) := regStep_keeps w2_2 (by decide) (by decide) (by decide)
  have w3_9 : HasWord s3 9 (connection a) := regStep_keeps w2_9 (by decide) (by decide) (by decide)
  have w3_25 : HasWord s3 25 (reg a.initial .x25) := regStep_keeps w2_25 (by decide) (by decide) (by decide)
  have w3_26 : HasWord s3 26 (reg a.initial .x26) := regStep_keeps w2_26 (by decide) (by decide) (by decide)
  have w3_27 : HasWord s3 27 (reg a.initial .x27) := regStep_keeps w2_27 (by decide) (by decide) (by decide)
  have w3_18 : HasWord s3 18 (p.state) := regStep_keeps w2_18 (by decide) (by decide) (by decide)
  have w3_11 : HasWord s3 11 (localWord p 0) := word_set (by decide) _
  have r4 := move_reg (src := 18) (dst := 10) e pc3 (by decide) (by decide) (by decide) p.state w3_18 rfl
  let s4 := regStep l.actualEntry 60 s3 10 (p.state)
  have pc4 : At (a := a) l s4 62 := r4.2
  have w4_2 : HasWord s4 2 (frame p) := regStep_keeps w3_2 (by decide) (by decide) (by decide)
  have w4_9 : HasWord s4 9 (connection a) := regStep_keeps w3_9 (by decide) (by decide) (by decide)
  have w4_25 : HasWord s4 25 (reg a.initial .x25) := regStep_keeps w3_25 (by decide) (by decide) (by decide)
  have w4_26 : HasWord s4 26 (reg a.initial .x26) := regStep_keeps w3_26 (by decide) (by decide) (by decide)
  have w4_27 : HasWord s4 27 (reg a.initial .x27) := regStep_keeps w3_27 (by decide) (by decide) (by decide)
  have w4_11 : HasWord s4 11 (localWord p 0) := regStep_keeps w3_11 (by decide) (by decide) (by decide)
  have w4_10 : HasWord s4 10 (p.state) := word_set (by decide) _
  have path := (((r1.1.append r2.1).append r3.1).append r4.1)
  have route : Steps p.entry (freeOps a) s s4 := by
    unfold freeOps event
    dsimp only
    unfold event at path
    rw [entry] at path
    simp only [entry, buffer_entry e]
    exact path
  have hit : AtSite a s4 62 := by unfold AtSite; rw [buffer_entry e];exact pc4.pc
  have mem : bytes a s4 = putLocal p (bytes a s) 0 (tlsValue a s) :=
    storeBytes (s := s1) e (stackFit e.geometry (d := 112) (by decide)).2.2 scope 56 (tlsValue a s) rfl
  have fix : Fixed a s4 := ⟨pc4.frame,w4_25,w4_26,w4_27⟩
  obtain ⟨ctrl,v,word⟩ := Control.localStore e h.toControl (m := arena a s) (fun _ _ => rfl)
    0 (by decide) (tlsValue a s) mem w4_2 fix
  obtain ⟨go,start,same⟩ := free_launch e ctrl hit w4_9 w4_10 w4_11
  refine ⟨launch p .tls s4,route.append go,start,?_,?_⟩
  · unfold arena;rw [same];exact v
  · rw [freeValue e,same,word]
    exact StreamAdvance.wordNat _ _

end Quic.Confirm.Machine.RISCV64
