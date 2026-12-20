import Expected.QuicStreamOutX86RemoveCall
import Proofs.QuicStreamOutX86DeleteSetup

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)

structure AtDelete (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (deleteSlots a)
  pc : s.rip = a.b.child .remove
  live : s.ms = none
  sp : s.regs.rsp = childSP os.profile a.b
  list : s.regs.rdi = listBase a.b
  arg : s.regs.rsi = cell os.profile a.b 32
  link : s.mem.readSize .q s.regs.rsp = resume a.b .remove

theorem enterDelete (e : Loaded l a) (z : RemoveImage a) (h : BeforeDelete a m n s) :
    let t := invoke a.b .remove s
    Path engine os.profile a.b [callEvent os.profile a.b .remove] s t ∧ AtDelete a m t := by
  intro t
  have act := h.active
  have dest : canonical (a.b.child (Call.remove).kind) = true := by
    change canonical (a.b.child .remove) = true
    apply (z.executable _ _).2
    simp [removeCode,Region.Contains]
    cases os <;> decide
  have path := invokePath .remove e act.frame act.pc act.live act.sp dest
  have top : childSP os.profile a.b = a.b.fp os.profile-8 := by
    rw [childSP,show os.profile.stack = 8 by cases os <;> rfl]
    rfl
  have sp : t.regs.rsp = childSP os.profile a.b := by
    change s.regs.rsp-8 = _
    rw [act.sp,top]
  have g := e.geometry
  have low : (childSP os.profile a.b).toNat + 8 ≤ (a.b.fp os.profile).toNat := by
    have bound := g.below
    have fs := g.fp_nat
    have st : os.profile.stack = 8 := by cases os <;> rfl
    rw [childSP,g.nested_sp,st]
    unfold writable depth at bound
    rw [st] at bound
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b .remove) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    rw [st] at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b .remove := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  have bank := h.bank.below hit low mem
  have pc : t.rip = a.b.child .remove := rfl
  exact ⟨path,frame,bank,pc,act.live,sp,h.list,h.arg,ret⟩

theorem AtDelete.inputs (h : AtDelete a m s) :
    wordAt (bytes s.mem) (cell os.profile a.b 32) = 0 ∧
    wordAt (bytes s.mem) (cell os.profile a.b 32+8) = 4 := by
  have upper : cell os.profile a.b 32+8 = cell os.profile a.b 40 := by
    unfold cell; rw [BitVec.add_assoc]; rfl
  rw [upper]
  exact ⟨h.bank.value _ _ (List.mem_cons_of_mem _ List.mem_cons_self),
    h.bank.value _ _ List.mem_cons_self⟩

theorem AtDelete.saved (h : AtDelete a m s) :
    Installed os.profile a.b m (bytes s.mem) (dataSlots a) :=
  h.bank.drop.drop

end Quic.StreamOut.X86_64
