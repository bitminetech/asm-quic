import Proofs.QuicOnCloseARM64Public
import Expected.QuicOnCloseARM64World
import Proofs.QuicOnCloseChanged

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
variable (c)



def writes : Writes c.d Memory where
  read m a := some (m.read8 a)
  patch m x := m.write64 x.1 x.2
  writes m x _ i hi := congrArg some (byteWritten m x.1 x.2 i hi)
  other m x _ a sep := by
    have f : MemoryFrame (fun b => b ≠ a) m (m.write64 x.1 x.2) :=
      MemoryFrame.word _ _ _ sep
    exact congrArg some (f.outside a (by simp))

theorem deltaFrame (xs : List Store) (ok : ∀ x ∈ xs, Allows c.d x.1) (m : Memory) :
    MemoryFrame (Delta c.d) m (xs.foldl (writes c).patch m) := by
  induction xs generalizing m with
  | nil => exact MemoryFrame.refl _ _
  | cons x xs ih =>
    have f := MemoryFrame.word m x.1 x.2 ((ok x (by simp)).delta c.loans)
    exact f.trans (ih (fun _ hit => ok _ (List.mem_cons_of_mem _ hit)) _)

end Quic.OnClose.ARM64
