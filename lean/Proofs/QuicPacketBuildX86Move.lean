import Proofs.QuicPacketBuildHeaderBytes
import Proofs.QuicPacketBuildX86InlineWalk

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {j : MoveSite} {q : Transfer} {xs : List UInt8} {slots : List (Nat × Address)}

def copyLog (j : MoveSite) (b : Buffers) (q : Transfer) : List Event :=
  byteLog j b q 0 q.count

theorem copyScope (e : Loaded l a) (r : Room a.b q) : Scoped os.profile a.b (copyLog j a.b q) :=
  byteLogScope (j := j) e r (Nat.zero_add _)

theorem copyCost (j : MoveSite) (b : Buffers) (q : Transfer) :
    (copyLog j b q).length ≤ 7*q.count+1 := by
  exact byteLogCost (j := j) b q 0 q.count

structure ReadyMove (a : Invocation os) (s : Cpu) (j : MoveSite)
    (q : Transfer) (slots : List (Nat × Address)) (xs : List UInt8) : Prop where
  active : Active a s j.off a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes s.mem) slots xs
  dst : s.regs.rdi = (q.dst a.b)
  src : s.regs.rsi = (q.src)
  count : s.regs.rcx = (BitVec.ofNat 64 q.count)

theorem copyRun (e : Loaded l a) (m : ReadyMove a s j q slots xs)
    (room : Room a.b q) (pos : q.pos = xs.length) :
    ∃ t, Path engine os.profile a.b (copyLog j a.b q) s t ∧
      Active a t (j.off+2) a.b.cursor ∧
      Prefix os.profile a.b (bytes a.initial.mem) (bytes t.mem) slots (xs ++ q.data (bytes a.initial.mem)) ∧
      t.regs.rdi = (q.endAt a.b) := by
  have h : Inline a q (bytes s.mem) s j.off 0 q.count :=
    ⟨m.active,Progress.start room _,Nat.zero_add _,
      by simpa [Quic.StreamRead.address] using m.dst,
      by simpa [Quic.StreamRead.address] using m.src,m.count⟩
  obtain ⟨t,path,act,put,dst⟩ := inlineWalk (j := j) e h
  exact ⟨t,path,act,m.placed.copy e.geometry room put pos,dst⟩

end Quic.PacketBuild.X86_64
