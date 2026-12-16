import Expected.QuicDetectLossRISCV64Checked
import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SafeRounds
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.HeapFree.Registered (Access)
variable {i : Nat} {item : Expected.Slot} {rows : List HistoryEntry} {row : HistoryEntry}

def pnLog (a : Invocation) : History := [.block (beforeSpace (buffers a)),.space (pnTrace a)]

theorem check_space (e : Loaded l a)
    (lead : Steps (buffers a).entry (beforeSpace (buffers a)) a.initial s)
    (entry : SpaceStart a s) (call : SpaceRun a (z.calls.load .space) s (pnTrace a) t) :
    Within a z a.initial (pnLog a) t 44 := by
  have pre := Within.localBlock z lead (check_beforeSpace e)
  have sub : Within a z s [.space (pnTrace a)] t 8 := by
    refine ⟨.space (entry.toLaunched.location e) call,?_⟩
    simp only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count,Nat.add_zero]
    exact (by decide : 7 ≤ 8)
  exact pre.cat sub

def ccLog (p : Buffers) (log : Option (List CCLost.TraceEvent)) : History :=
  [.block (skipCCTrace p)] ++ match log with
  | none => []
  | some es => [.block (ccSetup p),.congestion es]

theorem CCPhase.within (e : Loaded l a) {log} (phase : CCPhase a z.calls s log t) :
    Within a z s (ccLog (buffers a) log) t 32 := by
  cases phase with
  | skip zero test => exact (Within.localBlock z test (check_skipCCTrace e)).raise (by decide)
  | @call u v es t nz test setup entry run bound =>
    have pre := Within.localBlock z test (check_skipCCTrace e)
    have stage := Within.localBlock z setup (check_ccSetup e)
    have sub : Within a z v [.congestion es] t 16 := by
      refine ⟨.congestion (entry.toLaunched.location e) run,?_⟩
      simpa only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count,Nat.add_zero] using bound
    exact (pre.cat (stage.cat sub)).raise (by decide)

def pcLog (p : Buffers) (log : Option (List CCLost.TraceEvent)) : History :=
  [.block (skipPCTrace p)] ++ match log with
  | none => []
  | some es => [.block (pcSetup p),.persistent es]

theorem PCPhase.within (e : Loaded l a) {log} (phase : PCPhase a z.calls s log t) :
    Within a z s (pcLog (buffers a) log) t 48 := by
  cases phase with
  | skip zero test => exact (Within.localBlock z test (check_skipPCTrace e)).raise (by decide)
  | @call u v es t nz test setup entry run bound =>
    have pre := Within.localBlock z test (check_skipPCTrace e)
    have stage := Within.localBlock z setup (check_pcSetup e)
    have sub : Within a z v [.persistent es] t 39 := by
      refine ⟨.persistent (entry.location e) run,?_⟩
      simpa only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count,Nat.add_zero] using bound
    exact (pre.cat (stage.cat sub)).raise (by decide)


end Quic.DetectLoss.Machine.RISCV64
