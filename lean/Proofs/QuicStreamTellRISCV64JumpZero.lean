import Proofs.QuicStreamTellRISCV64TrimSites

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Move} {len i n : Nat}

def jumpZeroLog (b : Buffers) : List Event :=
  [⟨address b.entry 416,fetchWidth (address b.entry 416) 416,[]⟩]

theorem jumpZeroScope (e : Loaded l a) : Scoped .linuxRV a.b (jumpZeroLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 416)
    (by change 416 + _ ≤ 900;have := (fw 416).2;omega) (fw 416).1 noAccess) ?_
  exact .empty

theorem jumpZero (e : Loaded l a) (act : Active l a s 416) :
    ∃ t, Path engine .linuxRV a.b (jumpZeroLog a.b) s t ∧
      Active l a t 862 ∧ (bytes a t) = (bytes a s) := by
  obtain ⟨mv,atEnd⟩ := one_jal e (dest := 862) act.atSite (by decide +kernel)
    (inst416 s (e.controls _ act.atSite.frame).2.1) 446 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path := mv.path
  have log : [observe (address l.actualEntry 416) 416 s] = jumpZeroLog a.b := by
    rw [← e.located.entry];rfl
  rw [log] at path
  exact ⟨_,path,⟨atEnd,jump_keeps act.sp (by decide) (by decide),
    jump_keeps act.arena (by decide) (by decide),
    jump_keeps act.actions (by decide) (by decide),
    jump_keeps act.stream (by decide) (by decide),
    jump_keeps act.connection (by decide) (by decide),
    jump_keeps act.freed (by decide) (by decide)⟩,rfl⟩

def compactLog (b : Buffers) (q : Move) (len : Nat) :=
  shiftLog b q 0 len ++ (jumpZeroLog b ++ finishZeroLog b)

theorem compactReturn (e : Loaded l a) (c : Children RAMMachine) (shift : Shift a.b q len)
    (pos : 0 < len) (act : Active l a s 400)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (src : HasWord s 11 q.src)
    (dst : HasWord s 10 q.dst)
    (count : HasWord s 12 (BitVec.ofNat 64 len)) :
    ∃ t, Route engine .linuxRV a.b c ((compactLog a.b q len).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧ Unchanged .linuxRV a.b (copiedBytes q len m) (bytes a t) := by
  obtain ⟨u,run,next,after⟩ := compactBytes e shift pos act bank src dst count
  obtain ⟨v,jump,ready,same⟩ := jumpZero e next
  rw [← same] at after
  obtain ⟨t,tail,abi,ret,out⟩ := throughZero e c ready after
  rw [compactLog,List.map_append,List.map_append]
  exact ⟨t,(Route.block run (shiftScope e shift (Nat.zero_add _))).append
    ((Route.block jump (jumpZeroScope e)).append tail),abi,ret,out⟩

end Quic.StreamTell.RISCV64
