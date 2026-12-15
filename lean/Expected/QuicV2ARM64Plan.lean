import Expected.QuicV2Baseline
import Expected.QuicVgetARM64Baseline
import Requirements.QuicV2ARM64FirstShort
import Requirements.QuicV2ARM64Finish
import Requirements.QuicV2ARM64Stage
import Requirements.QuicV2ARM64CopyLoop
import Requirements.QuicV2ARM64SecondCall

namespace Quic.V2.ARM64
open Arm64 hiding TraceEvent
open Quic.Vget (TraceEvent relativeAddress)
open Registered (Public)

def imageBytes : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

def leafTrace (b src count dst n : Word) (w : Nat) : List TraceEvent :=
  let pure (off : Nat) : TraceEvent := (relativeAddress b off, none, none)
  Quic.Vget.path b src count dst n w
    0 [4] 8 [12,16,20,24,28] [pure 80,pure 84]
    32 [36,40] ([44,48],[]) 52 [56,60,64] 68 [pure 72,pure 76]

def sp (k : Public) := k.stack - 144
def clipped (k : Public) := min 8 (k.extent.toNat - k.first)
def cursor (k : Public) := relativeAddress k.wire k.first
def fits (n : Word) (w : Nat) := n ≠ 0#64 ∧ w ≤ n.toNat
instance (n : Word) (w : Nat) : Decidable (fits n w) := by unfold fits; infer_instance

def savesTrace (base : Word) (fp : Word) : List Quic.Vget.TraceEvent :=
  [(base, none, some (fp, 16)), (base + 4, none, none),
    (base + 8, none, some (fp + 16, 16)),
    (base + 12, none, some (fp + 32, 16)),
    (base + 16, none, some (fp + 48, 16)),
    (base + 20, none, some (fp + 64, 16)),
    (base + 24, none, some (fp + 80, 16))]

def setupTrace (base : Word) (count : Word) : List Quic.Vget.TraceEvent :=
  firstCallSites.map fun off =>
    (base + BitVec.ofNat 64 off,
      if off = 32 then some (count, 8) else none, none)

def testTrace (base : Word) (fp : Word) : List Quic.Vget.TraceEvent :=
  [(base + 52, none, none), (base + 56, some (fp + 112, 16), none),
   (base + 60, none, none), (base + 64, none, none), (base + 68, none, none),
   (base + 72, none, none)]

def spillsTrace (base : Word) (fp : Word) : List Quic.Vget.TraceEvent :=
  [(base + 76, none, some (fp + 128, 8)), (base + 80, none, none),
   (base + 84, none, none), (base + 88, none, none), (base + 92, none, none),
   (base + 96, none, some (fp + 104, 8)), (base + 100, none, none),
   (base + 104, none, none)]

def storesTrace (base : Word) (fp out : Word) : List Quic.Vget.TraceEvent :=
  [(base + 144, none, none), (base + 148, some (fp + 112, 16), none),
   (base + 152, some (fp + 128, 8), none), (base + 156, none, none),
   (base + 160, none, none), (base + 172, none, none), (base + 176, none, none),
   (base + 180, none, some (out, 16)),
   (base + 184, none, some (out + 16, 8)), (base + 188, none, none),
   (base + 192, none, none)]

def initialPlan (k : Public) :=
  savesTrace k.base (sp k) ++ setupTrace k.base k.count ++
    leafTrace k.leaf k.wire k.count (sp k + 112) k.extent k.first

def preparePlan (k : Public) :=
  spillsTrace k.base (sp k) ++ copyEvents k.base (cursor k) (sp k + 96) 0 (clipped k) ++
    secondCallTrace k.base ++
    leafTrace k.leaf (sp k + 96) (sp k + 104) (sp k + 112) (BitVec.ofNat 64 (clipped k)) k.second

def finalPlan (k : Public) :=
  if fits (BitVec.ofNat 64 (clipped k)) k.second then
    storesTrace k.base (sp k) k.out ++ epilogueTrace k.base (sp k)
  else secondRejectTrace k.base (sp k)

def restPlan (k : Public) :=
  if fits k.extent k.first then
    testTrace k.base (sp k) ++
      (if k.first < k.extent.toNat then preparePlan k ++ finalPlan k
       else emptyTrace k.base (sp k))
  else rejectTrace k.base (sp k)

def plan (k : Public) := initialPlan k ++ restPlan k

def links (k : Public) : List Word :=
  [k.base + 52] ++ (if fits k.extent k.first ∧ k.first < k.extent.toNat then [k.base + 144] else [])

end Quic.V2.ARM64
