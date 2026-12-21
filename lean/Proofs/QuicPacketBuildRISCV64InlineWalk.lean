import Proofs.QuicPacketBuildRISCV64InlineIter
import Proofs.QuicPacketBuildRISCV64MoveUtil

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Transfer}


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {i : Nat} {base : Bytes}


variable (j : MoveSite)

theorem inlineLoop (e : Loaded l a) (m : Inline l a q base s (nextMove j n) i n) :
    ∃ t, Path engine .linuxRV a.b (byteLog j a.b q i n) s t ∧
      Active l a t (j.off+18) a.b.cursor ∧
      HasWord t 24 a.b.sprec ∧
      Placed base (bytes a t) (q.dst a.b) (q.data base) ∧
      HasWord t 10 (q.endAt a.b) := by
  induction n generalizing i s with
  | zero => 
    have done : i = q.count := m.remaining
    refine ⟨s,.nil _,m.active,m.sprec,m.filled.complete done,?_⟩
    unfold Transfer.endAt
    rw [← done,← atByte_add]
    exact m.dst
  | succ n ih =>
    obtain ⟨u,path,step⟩ := inlineByte j e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

theorem inlineWalk (e : Loaded l a) (m : Inline l a q base s (j.off+0) i n) :
    ∃ t, Path engine .linuxRV a.b (gateLog j a.b ++ byteLog j a.b q i n) s t ∧
      Active l a t (j.off+18) a.b.cursor ∧
      HasWord t 24 a.b.sprec ∧
      Placed base (bytes a t) (q.dst a.b) (q.data base) ∧
      HasWord t 10 (q.endAt a.b) := by
  obtain ⟨u,path,step⟩ := inlineGate j e m
  obtain ⟨t,rest,last⟩ := inlineLoop j e step
  exact ⟨t,path.append rest,last⟩

end Quic.PacketBuild.RISCV64
