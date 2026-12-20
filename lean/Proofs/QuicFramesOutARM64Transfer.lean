import Proofs.QuicFramesOutARM64Feed

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFrame.Registered (Placed)
variable {xs : List (Nat × Address)} {n : Nat}

def errorCopyLog (p : Profile) (b : Buffers) (n : Nat) :=
  feedErrorLog p b ++ copyLog p b n .error 0 (VarField.error.encoded b).length

theorem transferError (e : Loaded l a)
    (res : PutResult a m n (putSaved os.profile (a.b.atByte n) xs) .error s)
    (fit : a.b.start + n + (VarField.error.encoded a.b).length ≤ 1184) :
    ∃ t m', Path engine os.profile a.b (errorCopyLog os.profile a.b n) s t ∧
      Scoped os.profile a.b (errorCopyLog os.profile a.b n) ∧
      Active a t 420 n ∧
      Installed os.profile a.b m' (bytes t.mem) xs ∧
      Placed m m' (a.b.atByte n) (VarField.error.encoded a.b) ∧
      reg t 0 = a.b.atByte (n + (VarField.error.encoded a.b).length) := by
  have g := e.geometry
  obtain ⟨u,first,move⟩ := feedError e res fit
  obtain ⟨v,run,h,written,dst⟩ := copyField e move
  obtain ⟨m',wrote,bank⟩ := res.slots.drop.drop.placed g fit written
  have scope := (feedErrorScope e).append (copyScope (i := 0) e fit (Nat.zero_add _))
  exact ⟨v,m',first.append run,scope,h,bank,wrote,dst⟩

def offsetCopyLog (p : Profile) (b : Buffers) (n : Nat) :=
  feedOffsetLog p b ++ copyLog p b n .offset 0 (VarField.offset.encoded b).length

theorem transferOffset (e : Loaded l a)
    (res : PutResult a m n (putSaved os.profile (a.b.atByte n) xs) .offset s)
    (fit : a.b.start + n + (VarField.offset.encoded a.b).length ≤ 1184) :
    ∃ t m', Path engine os.profile a.b (offsetCopyLog os.profile a.b n) s t ∧
      Scoped os.profile a.b (offsetCopyLog os.profile a.b n) ∧
      Active a t 744 n ∧
      Installed os.profile a.b m' (bytes t.mem) xs ∧
      Placed m m' (a.b.atByte n) (VarField.offset.encoded a.b) ∧
      reg t 0 = a.b.atByte (n + (VarField.offset.encoded a.b).length) := by
  have g := e.geometry
  obtain ⟨u,first,move⟩ := feedOffset e res fit
  obtain ⟨v,run,h,written,dst⟩ := copyField e move
  obtain ⟨m',wrote,bank⟩ := res.slots.drop.drop.placed g fit written
  have scope := (feedOffsetScope e).append (copyScope (i := 0) e fit (Nat.zero_add _))
  exact ⟨v,m',first.append run,scope,h,bank,wrote,dst⟩

end Quic.FramesOut.ARM64
