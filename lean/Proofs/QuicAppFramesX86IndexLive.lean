import Expected.QuicAppFramesX86IndexCall
import Proofs.QuicAppFramesIndexLink
import Proofs.QuicAppFramesX86FirstIndex
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {x : Slot} {m : Bytes} {n : Nat}

def lookupSlots (a : Invocation os) (x : Slot) :=
  (indexOffset os.profile,BitVec.ofNat 64 x.index.toNat) :: dataSlots a

structure BeforeLookup (a : Invocation os) (m : Bytes) (n : Nat)
    (x : Slot) (s : Cpu) : Prop where
  active : Active a s (callOffset .lookup) n
  bank : Installed os.profile a.b m (bytes s.mem) (lookupSlots a x)
  table : s.regs.rdi = tablePtr a.b
  input : s.regs.rsi = indexInput os.profile a.b
  output : s.regs.rdx = indexOutput os.profile a.b

structure AtLookup (a : Invocation os) (m : Bytes) (x : Slot) (s : Cpu) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (lookupSlots a x)
  pc : s.rip = a.b.child .index
  live : s.ms = none
  sp : s.regs.rsp = childSP os.profile a.b
  table : s.regs.rdi = tablePtr a.b
  input : s.regs.rsi = indexInput os.profile a.b
  output : s.regs.rdx = indexOutput os.profile a.b
  arena : s.regs.r15 = a.b.arena
  direction : s.flags.df = false
  link : s.mem.readSize .q s.regs.rsp = resume a.b Call.lookup

theorem enterLookup (e : Loaded l a) (z : IndexImage a) (h : BeforeLookup a m n x s) :
    let t := invoke a.b Call.lookup s
    Path engine os.profile a.b [callEvent os.profile a.b Call.lookup] s t ∧ AtLookup a m x t := by
  intro t
  have act := h.active
  have dest : canonical (a.b.child Call.lookup.kind) = true := by
    change canonical (a.b.child .index) = true
    apply (z.executable _ _).2
    simp [indexText, StreamAt.Registered.fetchExtent,Region.Contains]
    cases os <;> decide
  have path := invokePath Call.lookup e act.frame act.pc act.live act.sp dest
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
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b Call.lookup) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    rw [st] at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b Call.lookup := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  have bank := h.bank.below hit low mem
  have pc : t.rip = a.b.child .index := (rfl : a.b.child Call.lookup.kind = a.b.child .index)
  exact ⟨path,frame,bank,pc,act.live,sp,h.table,h.input,h.output,act.arena,act.direction,ret⟩

theorem AtLookup.values (h : AtLookup a m x s) (e : Loaded l a)
    (table : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table) :
    s.mem.readSize .q (tablePtr a.b) = BitVec.ofNat 64 a.b.table ∧
    s.mem.readSize .q (indexInput os.profile a.b) = BitVec.ofNat 64 x.index.toNat := by
  have g := e.geometry
  have tab : (tablePtr a.b).toNat+8 ≤ 2^64 := subvalid g.state (indexTable g)
  have inp : (indexInput os.profile a.b).toNat+8 ≤ 2^64 := subvalid g.scratch (indexIn g)
  rw [Quic.TPWrite.X86_64.read_word _ _ tab,Quic.TPWrite.X86_64.read_word _ _ inp]
  exact ⟨(sameWord g.state (indexTable g) (fun _ => h.bank.state g)).trans table,
    h.bank.value (indexOffset os.profile) _ List.mem_cons_self⟩

end Quic.AppFrames.X86_64
