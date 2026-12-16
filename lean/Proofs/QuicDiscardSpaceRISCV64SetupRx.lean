import Expected.QuicDiscardSpaceRISCV64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicDiscardSpaceRISCV64FreePoint
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)


theorem launch_rx (e : Loaded l a) {v : RAMMachine} {value : Address}
    (cv : At (a := a) l v 96) (c : Control a v)
    (st : HasWord v 25 (buffers a).state) (conn : HasWord v 9 (connection a))
    (ptr : HasWord v 19 (pn a)) (regs : TimerRegs v) (param : getLocal (buffers a) (bytes a v) 0 = value) :
    let p := buffers a
    ∃ t, Steps p.entry [event p 96,event p 98,callEvent p .rx] v t ∧
      FreeStart a .receive t ∧ bytes a t = bytes a v ∧ freePayload a t = value.toNat := by
  let p := buffers a
  have base := buffer_entry e
  have spv := c.sp
  have read := param
  have arg := one_addi (src := 2) (dst := 11) e cv (by decide) (by decide) (by decide)
    (frame p) spv 112 rfl
  let w := regStep l.actualEntry 96 v 11 (localWord p 0)
  have cw : At (a := a) l w 98 := arg.2
  have mv := move_reg (src := 25) (dst := 10) e cw (by decide) (by decide) (by decide)
    p.state (regStep_keeps (st) (by decide) (by decide) (by decide)) rfl
  let t := regStep l.actualEntry 98 w 10 p.state
  have ct : At (a := a) l t 100 := mv.2
  have atCall : AtSite a t (callOffset .rx) := by unfold AtSite;rw [base];exact ct.pc
  obtain ⟨call,ip,fixed⟩ := launch_run e ct.frame .rx atCall (dest_aligned e .rx)

  have run : Steps p.entry [event p 96,event p 98] v t := by
    unfold event
    rw [show p.entry = l.actualEntry from base]
    exact arg.1.append mv.1
  have parameter : HasWord w 11 (p.arg .linuxRV) := by rw [local_arg];exact word_set (by decide) _
  have stable : bytes a (launch p .rx t) = bytes a v :=
    bytes_mem_congr (a := a) (s := launch p .rx t) (t := v) rfl
  have saved := c.saved
  have wr := c.writes
  rw [← stable] at saved wr read
  refine ⟨launch p .rx t,run.append call,⟨ip,?_,launch_link p .rx t,fixed,saved,wr,?_,?_,?_,?_,?_,?_⟩,stable,?_⟩
  · exact launch_word p .rx (regStep_keeps (regStep_keeps (spv) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .rx (regStep_keeps (regStep_keeps (st) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .rx (regStep_keeps (regStep_keeps (conn) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .rx (regStep_keeps (regStep_keeps (ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · have rw : TimerRegs w := regs.set (by decide) (by decide)
    have rt : TimerRegs t := rw.set (by decide) (by decide)
    exact rt.launched p .rx
  · exact launch_word p .rx (word_set (by decide) _) (by decide) (by decide) (by decide)
  · exact launch_word p .rx (regStep_keeps (parameter) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · rw [local_value e]
    exact congrArg BitVec.toNat (read)

theorem start_rx (e : Loaded l a)
    (h : FreePoint a .receive s) : ∃ t, HandoffFree a .receive s t := by
  let p := buffers a
  let value := handle a .receive s
  have field := handle_field a .receive

  have base := buffer_entry e
  have pc : At (a := a) l s 90 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have scope : canRead p (pn a + 392) 8 :=
    ⟨by decide,field.aligned e.geometry,.inl (field.area e.geometry)⟩
  let v0 := mappedBytes (mapping a s) (pn a + 392) 8
  have pick : v0 = value := prior_word (s := s) (orig := arena a s) (fun _ _ => rfl) e field
  have load := one_load8 (src := 19) (dst := 10) e pc (by decide) (by decide) (by decide)
    (pn a) h.ptr 392 rfl (pn a + 392) rfl scope
  let u := regStep l.actualEntry 90 s 10 v0
  have cu : At (a := a) l u 94 := load.2
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have place : canWrite p (localWord p 0) 8 := by
    rw [← local_arg]
    exact ⟨by decide,e.geometry.arg_align e.stackAligned,.inr e.geometry.local_word⟩
  have store := one_store8 (base := 2) (src := 10) e cu (by decide) (by decide) (by decide)
    (frame p) v0 (localWord p 0) sp (word_set (by decide) _) 112 rfl rfl place place.2.1
  let v := storeStep l.actualEntry 94 u (a.physical (localWord p 0)) 8 (v0.setWidth (8*8))
  have cv : At (a := a) l v 96 := store.2
  have mem : bytes a v = putLocal p (bytes a s) 0 v0 :=
    storeBytes (s := u) (v := localWord p 0) e (by rw [← local_arg];exact e.geometry.arg_valid)
      place 94 v0 rfl
  have spv : HasWord v 2 (frame p) := store_keeps sp (by decide) (by decide)
  obtain ⟨c,view,read⟩ := Control.localStore (t := v) (m := arena a s) e h.toControl
    (fun _ _ => rfl) 0 (by decide) v0 mem spv cv.frame
  have st : HasWord v 25 p.state := store_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have conn : HasWord v 9 (connection a) := store_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have ptr : HasWord v 19 (pn a) := store_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide)


  have run : Steps p.entry [event p 90 [(.read,pn a + 392,8)],
      event p 94 [(.write,localWord p 0,8)]] s v := by
    have loc : s.regs.get? .x19 = some (pn a) := h.ptr
    have frameSp : u.regs.get? .x2 = some (frame p) := sp
    unfold event
    rw [show p.entry = l.actualEntry from base]
    simpa only [observe,reg,loc,frameSp,Option.getD_some,List.cons_append,List.nil_append,
      localWord,slot] using load.1.append store.1

  obtain ⟨t,finish,entered,stable,result⟩ := launch_rx e cv c st conn ptr (TimerRegs.stored (h.timerRegs.set (by decide) (by decide))) read
  refine ⟨t,run.append finish,entered,?_,result.trans (congrArg BitVec.toNat pick)⟩
  unfold arena
  rw [stable]
  exact view

end Quic.DiscardSpace.Machine.RISCV64
