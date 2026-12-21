import Proofs.QuicPacketBuildRISCV64Return
import Proofs.QuicPacketBuildRISCV64Front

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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap .linuxRV} {t : RAMMachine} {es : FramesLog}

open Quic.StreamFree.Registered (wordAt written)

def emitRoute (b : Buffers) (n : Nat) (es : FramesLog) : List (Observation FullLog) :=
  (((pnLog b (payloadStart b - b.start - 4)).map Observation.step ++
    (framesSetupLog b).map Observation.step) ++
    [.step (callEvent b .frames),.nested .frames (.inr (.inr (.inr es)))]) ++
    (reportLog b n).map Observation.step

theorem throughFrames (e : Loaded l a) (img : Images a d) (c : NumberReady l a s xs gap)
    (sel : Selected a.b (bytes a a.initial) xs gap) :
    ∃ es t, Route engine .linuxRV a.b (children img)
      (emitRoute a.b (payloadSize a.b (bytes a a.initial)) es) s t ∧
      FramesObserved a d es ∧ AtReturn l a t := by
  obtain ⟨u,pn,wrote⟩ := pnPath e c
  obtain ⟨v,setup,ready⟩ := framesSetup e wrote
  obtain ⟨events,w,run,seen,back⟩ := framesInvoke e img.frames ready sel
  obtain ⟨t,put,done⟩ := throughReport e back (children img)
  have offset : payloadStart a.b - a.b.start - 4 = xs.length+gap := by
    rw [← sel.cursor,frameStart,sizeWithPN]
    omega
  have call := run.liftCalls (d := children img) (fun x => .inr (.inr (.inr x)))
    (permit := fun k => k = .frames)
    (by
      refine (OnlyCalls.steps _ _).append ?_
      intro k log mem
      cases List.mem_singleton.mp mem
      rfl) (by rintro k rfl _ _;rfl) (by rintro k rfl _ _ _ h;exact h)
  refine ⟨events,t,?_,seen,done⟩
  rw [emitRoute,offset]
  exact .append (.append (.append (.block pn (pnScope e c.bytesSet.fit))
    (.block setup (framesSetupScope e))) call) put

def Suffix (a : Invocation) (d : FrameMap .linuxRV) (ys : List (Observation FullLog)) :=
  if a.b.space = 0 ∧ retryBudget a.b < retryCount a.b then ys = []
  else ∃ es, FramesObserved a d es ∧ ys = emitRoute a.b (payloadSize a.b (bytes a a.initial)) es

theorem throughSuffix (e : Loaded l a) (img : Images a d) (c : HeaderEnd l a s) :
    ∃ ys t, Route engine .linuxRV a.b (children img) ys s t ∧
      Suffix a d ys ∧ AtReturn l a t := by
  unfold HeaderEnd at c
  by_cases short : a.b.space = 2
  · rw [if_pos short] at c
    obtain ⟨log,t,run,seen,back⟩ := throughFrames e img c (selectedShort _ short)
    refine ⟨_,t,run,?_,back⟩
    rw [Suffix,if_neg (by omega)]
    exact ⟨log,seen,rfl⟩
  rw [if_neg short] at c
  by_cases init : a.b.space = 0
  · rw [if_pos init] at c
    by_cases bad : retryBudget a.b < retryCount a.b
    · rw [if_pos bad] at c
      refine ⟨[],s,.block (es := []) (.nil _) Scoped.empty,?_,c.blocked e init bad⟩
      rw [Suffix,if_pos ⟨init,bad⟩]
      rfl
    rw [if_neg bad] at c
    obtain ⟨log,t,run,seen,back⟩ := throughFrames e img c (selectedInitial e.geometry _ init (by omega))
    refine ⟨_,t,run,?_,back⟩
    rw [Suffix,if_neg (fun h => bad h.2)]
    exact ⟨log,seen,rfl⟩
  rw [if_neg init] at c
  obtain ⟨log,t,run,seen,back⟩ := throughFrames e img c (selectedLong e.geometry _ short init)
  refine ⟨_,t,run,?_,back⟩
  rw [Suffix,if_neg (fun h => init h.1)]
  exact ⟨log,seen,rfl⟩

end Quic.PacketBuild.RISCV64
