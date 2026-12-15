import Expected.QuicV2X86_64Fetch
import Expected.QuicSetLossTimerRFCPath

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

abbrev Row := Nat × TraceEvent
def site (k : Public) (i : Nat) := atOffset k.base offsets[i]!
def bare (k : Public) (i : Nat) : Row := (i,site k i,none,none)
def read (k : Public) (i : Nat) (p : Val) (n : Nat := 8) : Row := (i,site k i,some (p,n),none)
def write (k : Public) (i : Nat) (p : Val) (n : Nat := 8) : Row := (i,site k i,none,some (p,n))
def events (xs : List Row) := xs.map Prod.snd
def fp (k : Public) := k.stack - 144
def cursor (k : Public) := relativeAddress k.wire k.first
def clipped (k : Public) := min 8 (k.extent.toNat-k.first)
def count (k : Public) := BitVec.ofNat 64 (clipped k)
def fits (n : Val) (w : Nat) := n ≠ 0#64 ∧ w ≤ n.toNat
instance (n : Val) (w : Nat) : Decidable (fits n w) := by unfold fits;infer_instance

def beginRows (k : Public) : List Row :=
  [write k 0 (fp k+136),write k 1 (fp k+128),write k 2 (fp k+120),write k 3 (fp k+112),
   write k 4 (fp k+104),write k 5 (fp k+96),bare k 6,bare k 7,read k 8 k.count,
   bare k 9,bare k 10,bare k 11,write k 12 (fp k)]

def testRows (k : Public) := [bare k 13,bare k 14]
def dispatchRows (k : Public) :=
  [read k 15 (fp k+64),read k 16 (fp k+56),bare k 17,bare k 18,bare k 19,bare k 20]
def setupRows (k : Public) :=
  [write k 21 (fp k+72),write k 22 (fp k+80),bare k 23,bare k 24,bare k 25,bare k 26,
   bare k 27,write k 28 (fp k+48),bare k 29]
def copyRows (k : Public) (j : Nat) :=
  [read k 30 (relativeAddress (cursor k) j) 1,write k 31 (relativeAddress (fp k+40) j) 1,
   bare k 32,bare k 33,bare k 34]
def copyEvents (k : Public) (i n : Nat) : List TraceEvent :=
  match n with
  | 0 => []
  | j+1 => events (copyRows k i) ++ copyEvents k (i+1) j

def callRows (k : Public) := [bare k 35,bare k 36,bare k 37,write k 38 (fp k)]
def checkRows (k : Public) :=
  [read k 39 (fp k+72),read k 40 (fp k+80),bare k 41,bare k 42]
def goodRows (k : Public) :=
  [read k 43 (fp k+56),bare k 44,read k 45 (fp k+64),bare k 46,bare k 49,bare k 50,bare k 51,
   write k 52 k.out,write k 53 (k.out+8),write k 54 (k.out+16),bare k 55,bare k 56]
def badRows (k : Public) := [bare k 47,bare k 48,bare k 49,bare k 50,bare k 57]
def endRows (k : Public) :=
  [bare k 58,read k 59 (fp k+96),read k 60 (fp k+104),read k 61 (fp k+112),
   read k 62 (fp k+120),read k 63 (fp k+128),read k 64 (fp k+136),read k 65 k.stack]

def leafTrace (k : Public) (src len n : Val) (w : Nat) :=
  let pure (off : Nat) : TraceEvent := (atOffset k.leaf off,none,none)
  let ret (off : Nat) : TraceEvent := (atOffset k.leaf off,some (fp k,8),none)
  Quic.Vget.path k.leaf src len (fp k+56) n w
    0 [3,6] 8 [11,14,17,23,26,29] [pure 71,ret 76]
    31 [34,38] ([43,46],[48]) 52 [56,59,62] 64 [pure 68,ret 70]

def firstPlan (k : Public) :=
  events (beginRows k) ++ leafTrace k k.wire k.count k.extent k.first ++ events (testRows k)
def secondPlan (k : Public) :=
  events (setupRows k) ++ copyEvents k 0 (clipped k) ++ events (callRows k) ++
    leafTrace k (fp k+40) (fp k+48) (count k) k.second ++ events (checkRows k)
def restPlan (k : Public) :=
  if fits k.extent k.first then
    events (dispatchRows k) ++ (if k.first < k.extent.toNat then
      secondPlan k ++ (if fits (count k) k.second then events (goodRows k) else events (badRows k))
    else events (badRows k))
  else []
def plan (k : Public) := firstPlan k ++ restPlan k ++ events (endRows k)
def links (k : Public) := [k.base + 36] ++
  (if fits k.extent k.first ∧ k.first < k.extent.toNat then [k.base + 139] else [])

def advance (b : Val) (s : Cpu) : Option Cpu := do
  let i ← if (s.rip-b).toNat < 219 then fetch b s else Quic.Vget.X86_64.fetch (b-57968) s
  return step i s

def Away (b r : Val) := 219 ≤ (r-b).toNat ∧ 77 ≤ (r-(b-57968)).toNat

inductive Route (b : Val) : Cpu → List TraceEvent → List Val → Cpu → Prop where
  | single {s : Cpu} {i : Instr} : s.ms = none → fetch b s = some i → (s.rip-b).toNat < 219 →
      Route b s [observe i s] [] (step i s)
  | done (s) : Route b s [] [] s
  | invoke {s t : Cpu} : Quic.Vget.X86_64.Entry (b-57968) s →
      Quic.Vget.X86_64.Fetched (b-57968) s (Quic.Vget.X86_64.expectedTrace (b-57968) s) t →
      t.rip = s.mem.readSize .q s.regs.rsp →
      Route b s (Quic.Vget.X86_64.expectedTrace (b-57968) s) [t.rip] t
  | append {s t u xs ys a c} : Route b s xs a t → Route b t ys c u →
      Route b s (xs ++ ys) (a ++ c) u

end Quic.V2.X86_64
