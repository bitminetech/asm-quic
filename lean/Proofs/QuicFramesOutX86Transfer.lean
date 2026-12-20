import Proofs.QuicFramesOutX86Feed

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFrame.Registered (Placed)
variable {xs : List (Nat × Address)} {n : Nat}

def errorCopyLog (p : Profile) (b : Buffers) (n : Nat) :=
  feedErrorLog p b ++ copyLog p b n .error 0 (VarField.error.encoded b).length ++
    [⟨b.entry+429,3,[]⟩]

theorem transferError (e : Loaded l a)
    (res : PutResult a m 0 (putSaved os.profile (a.b.atByte n) xs) .error s)
    (fit : a.b.start + n + (VarField.error.encoded a.b).length ≤ 1184) :
    ∃ t m', Path engine os.profile a.b (errorCopyLog os.profile a.b n) s t ∧
      Scoped os.profile a.b (errorCopyLog os.profile a.b n) ∧
      Active a t 432 0 ∧
      Installed os.profile a.b m' (bytes t.mem) xs ∧
      Placed m m' (a.b.atByte n) (VarField.error.encoded a.b) ∧
      t.regs.rax = a.b.atByte (n + (VarField.error.encoded a.b).length) := by
  have g := e.geometry
  obtain ⟨u,first,move⟩ := feedError e res fit
  obtain ⟨v,run,h,written,dst⟩ := copyField e move
  obtain ⟨m',wrote,bank⟩ := res.slots.drop.drop.placed g fit written
  have scope := (feedErrorScope e).append (copyScope (i := 0) e fit (Nat.zero_add _))
  have pc : v.rip = a.b.entry+429 := h.pc
  have r := at_inst429 (s := v) e h.frame h.live pc
  change Path engine os.profile a.b [⟨v.rip,3,[]⟩] v (inst429 v) at r
  rw [pc] at r
  have p : (inst429 v).rip = a.b.entry+432 := by
    change v.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  refine ⟨_,m',(first.append run).append r,scope.append ?_,
    ⟨h.frame,p,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    bank,wrote,dst⟩
  exact Scoped.cons (g.observed (d := 429) (by rw [size os];decide) (by decide) noAccess) .empty

def offsetCopyLog (p : Profile) (b : Buffers) (n : Nat) :=
  feedOffsetLog p b ++ copyLog p b n .offset 0 (VarField.offset.encoded b).length ++
    [⟨b.entry+814,3,[]⟩]

theorem transferOffset (e : Loaded l a)
    (res : PutResult a m n (putSaved os.profile (a.b.atByte n) xs) .offset s)
    (fit : a.b.start + n + (VarField.offset.encoded a.b).length ≤ 1184) :
    ∃ t m', Path engine os.profile a.b (offsetCopyLog os.profile a.b n) s t ∧
      Scoped os.profile a.b (offsetCopyLog os.profile a.b n) ∧
      Active a t 817 n ∧
      Installed os.profile a.b m' (bytes t.mem) xs ∧
      Placed m m' (a.b.atByte n) (VarField.offset.encoded a.b) ∧
      t.regs.rax = a.b.atByte (n + (VarField.offset.encoded a.b).length) := by
  have g := e.geometry
  obtain ⟨u,first,move⟩ := feedOffset e res fit
  obtain ⟨v,run,h,written,dst⟩ := copyField e move
  obtain ⟨m',wrote,bank⟩ := res.slots.drop.drop.placed g fit written
  have scope := (feedOffsetScope e).append (copyScope (i := 0) e fit (Nat.zero_add _))
  have pc : v.rip = a.b.entry+814 := h.pc
  have r := at_inst814 (s := v) e h.frame h.live pc
  change Path engine os.profile a.b [⟨v.rip,3,[]⟩] v (inst814 v) at r
  rw [pc] at r
  have p : (inst814 v).rip = a.b.entry+817 := by
    change v.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  refine ⟨_,m',(first.append run).append r,scope.append ?_,
    ⟨h.frame,p,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    bank,wrote,dst⟩
  exact Scoped.cons (g.observed (d := 814) (by rw [size os];decide) (by decide) noAccess) .empty

end Quic.FramesOut.X86_64
