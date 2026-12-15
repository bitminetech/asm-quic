import Expected.QuicV2RISCV64Body

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false


def bare (k : Public) (i : Nat) : TraceEvent := (relativeAddress k.base i,none,none)
def rd (k : Public) (i : Nat) (p : Address) (n : Nat := 8) : TraceEvent :=
  (relativeAddress k.base i,some (p,n),none)
def wr (k : Public) (i : Nat) (p : Address) (n : Nat := 8) : TraceEvent :=
  (relativeAddress k.base i,none,some (p,n))
def fp (k : Public) := frameStack k.stack
def cell (k : Public) (i : Nat) := relativeAddress (fp k) i
def cursor (k : Public) := relativeAddress k.wire k.first
def clipped (k : Public) := min 8 (k.extent.toNat-k.first)
def count (k : Public) := BitVec.ofNat 64 (clipped k)
def fits (n : Address) (w : Nat) := n ≠ 0#64 ∧ w ≤ n.toNat
instance (n : Address) (w : Nat) : Decidable (fits n w) := by unfold fits; infer_instance

def startRows (k : Public) := bare k 0 :: (List.range 13).map fun i => wr k (2+2 * i) (cell k (8 * i))
def beginRows (k : Public) :=
  [bare k 28,rd k 30 k.count,bare k 34,bare k 36,bare k 38,bare k 40]
def dispatchRows (k : Public) :=
  [rd k 46 (cell k 128),rd k 48 (cell k 136),bare k 50,bare k 54,bare k 56]
def setupRows (k : Public) :=
  [wr k 60 (cell k 144),bare k 62,bare k 66,bare k 68] ++
    (if 8 < k.extent.toNat-k.first then [bare k 72] else []) ++
    [wr k 74 (cell k 120),bare k 76,bare k 78]
def copyRows (k : Public) (j : Nat) :=
  [bare k 80,rd k 84 (relativeAddress (cursor k) j) 1,bare k 88,
   wr k 92 (cell k (112+j)) 1,bare k 96,bare k 98]
def copyEvents (k : Public) (i n : Nat) : List TraceEvent :=
  match n with
  | 0 => []
  | j+1 => copyRows k i ++ copyEvents k (i+1) j
def callRows (k : Public) := [bare k 102,bare k 104,bare k 108,bare k 112]
def goodRows (k : Public) :=
  [rd k 118 (cell k 128),rd k 120 (cell k 136),rd k 122 (cell k 144),bare k 124,
   bare k 126,bare k 132,bare k 134,wr k 138 k.out,wr k 142 (relativeAddress k.out 8),
   wr k 146 (relativeAddress k.out 16),bare k 150,bare k 152]
def badRows (k : Public) := [bare k 128,bare k 130,bare k 132,bare k 154]
def endRows (k : Public) :=
  ((List.range 13).map fun i => rd k (156+2 * i) (cell k (8 * i))) ++ [bare k 182,bare k 184]
def leafTrace (k : Public) (src len n : Address) (w : Nat) :=
  let pure (off : Nat) : TraceEvent := (relativeAddress k.leaf off,none,none)
  Quic.Vget.path k.leaf src len (cell k 128) n w
    0 [2] 4 [8,12,14,18] [pure 56,pure 58]
    22 [24] ([28],[32]) 36 [40,42,46,48] 50 [pure 52,pure 54]
def firstPlan (k : Public) :=
  beginRows k ++ leafTrace k k.wire k.count k.extent k.first ++ [bare k 44]
def secondPlan (k : Public) :=
  setupRows k ++ copyEvents k 0 (clipped k) ++ callRows k ++
    leafTrace k (cell k 112) (cell k 120) (count k) k.second ++ [bare k 116]
def restPlan (k : Public) :=
  if fits k.extent k.first then
    dispatchRows k ++ (if k.first < k.extent.toNat then
      secondPlan k ++ (if fits (count k) k.second then goodRows k else badRows k)
    else badRows k)
  else []
def bodyPlan (k : Public) := firstPlan k ++ restPlan k
def plan (k : Public) := startRows k ++ bodyPlan k ++ endRows k

end Quic.V2.RISCV64
