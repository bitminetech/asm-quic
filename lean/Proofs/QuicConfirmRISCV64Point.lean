import Proofs.QuicConfirmRISCV64Locals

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

structure Pointed (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s 30
  base : HasWord s 10 (buffers a).state
  connPtr : HasWord s 9 (connection a)
  firstWord : getLocal (buffers a) (bytes a s) 0 = conn a
  scratch : Scratch s
  view : View (buffers a) (arena a s) (arena a a.initial)
  savedBase : HasWord s 18 (buffers a).state

def pointTrace (p : Buffers) := [event p 26 [(.write,localWord p 0,8)],event p 28]

theorem point_run (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (pointTrace (buffers a)) s t ∧ Pointed a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 26 := ⟨by rw [← base]; exact h.pc,h.fixed.1⟩
  have scope := (stackScope e 112 (by decide) (by decide)).2
  have write := one_store8 (base := 2) (src := 9) e pc (by decide) (by decide) (by decide)
    (frame p) (conn a) (slot p 112) h.sp h.offset 112 rfl rfl scope scope.2.1
  let u := storeStep l.actualEntry 26 s (a.physical (slot p 112)) 8 ((conn a).setWidth (8*8))
  have pc1 : At (a := a) l u 28 := write.2
  have sp : HasWord u 2 (frame p) := store_keeps h.sp (by decide) (by decide)
  have fix : Fixed a u := ⟨pc1.frame,store_keeps h.fixed.2.1 (by decide) (by decide),
    store_keeps h.fixed.2.2.1 (by decide) (by decide),store_keeps h.fixed.2.2.2 (by decide) (by decide)⟩
  have mem : bytes a u = putLocal p (bytes a s) 0 (conn a) :=
    storeBytes e (stackFit e.geometry (d := 112) (by decide)).2.2 scope 26 (conn a) rfl
  obtain ⟨ctrl,v,word⟩ := Control.localStore e h.toControl h.view 0 (by decide) (conn a) mem sp fix
  have dest : HasWord u 9 (conn a) := store_keeps h.offset (by decide) (by decide)
  have node : HasWord u 18 p.state := store_keeps h.savedBase (by decide) (by decide)
  have add := one_add (lhs := 9) (rhs := 18) (dst := 9) e pc1 (by decide) (by decide)
    (by decide) (by decide) (conn a) p.state dest node rfl
  dsimp only at add
  rw [BitVec.add_comm (conn a) p.state] at add
  let t := regStep l.actualEntry 28 u 9 (connection a)
  have pc2 : At (a := a) l t 30 := add.2
  have obs : observe (address l.actualEntry 26) 26 s = event p 26 [(.write,localWord p 0,8)] := by
    have rsp : s.regs.get? .x2 = some (frame p) := h.sp
    unfold event
    rw [base]
    simp [observe,reg,rsp,localWord,slot]
  have path := write.1.append add.1
  rw [obs] at path
  refine ⟨t,?_,⟨regStep_keeps sp (by decide) (by decide) (by decide),
    ⟨pc2.frame,regStep_keeps fix.2.1 (by decide) (by decide) (by decide),
      regStep_keeps fix.2.2.1 (by decide) (by decide) (by decide),
      regStep_keeps fix.2.2.2 (by decide) (by decide) (by decide)⟩,ctrl.saved,ctrl.writes⟩,?_,
    regStep_keeps (store_keeps h.base (by decide) (by decide)) (by decide) (by decide) (by decide),
    word_set (by decide) _,word,h.scratch.storeStep.regStep,v,regStep_keeps node (by decide) (by decide) (by decide)⟩
  · unfold pointTrace event
    unfold event at path
    rw [base] at path ⊢
    exact path
  · unfold AtSite;rw [buffer_entry e];exact pc2.pc

end Quic.Confirm.Machine.RISCV64
