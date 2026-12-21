import Proofs.QuicOnAckRISCV64Walk

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def historyLog (b : Buffers) (q : Request) (rs : List Range) (rows : List Receipt) (u : Bytes) :=
  if sent b u = 0 then sentBaseLog b else
    sentBaseLog b ++ (trailerLog b ++ (arrayLog b (trailer b u) ++
      walkLog b q rs (largest b u) (historyBase b u) rows))

theorem historyBound (b : Buffers) (q : Request) (rs : List Range) (rows : List Receipt) (u : Bytes) :
    (historyLog b q rs rows u).length ≤ 14 + rows.length * (29+12*rs.length) := by
  have bound := walkBound b q rs (largest b u) (historyBase b u) rows
  unfold historyLog
  split <;> simp only [List.length_append,sentBaseLog,trailerLog,arrayLog,List.length_cons,List.length_nil] <;> omega

theorem scanTable (e : Loaded l a) (h : Sweep l a q k m u z s 140) {rows : List Receipt}
    (table : Table a.b u rows) (ranges : Ranges a.b q u 0 rs) (fit : 16 ≤ a.b.rangeExtent) :
    let log := historyLog a.b q rs rows u
    let mem := markRows q.space rs u (historyBase a.b u) rows
    let result := scanReceipts q.space (largest a.b u) rs rows z
    Scoped .linuxRV a.b log ∧ Ranges a.b q mem 0 rs ∧ largest a.b mem = largest a.b u ∧
    ∃ t, Path engine .linuxRV a.b log s t ∧ Sweep l a q k m mem result t 272 := by
  obtain ⟨s1,r0,h1,base⟩ := sentBase e h
  dsimp only [historyLog]
  by_cases empty : sent a.b u = 0
  · rw [if_pos empty] at h1 ⊢
    rw [table.absent empty]
    exact ⟨sentBaseScope e,ranges,rfl,s1,r0,h1⟩
  rw [if_neg empty] at h1 ⊢
  obtain ⟨layout,count,rows⟩ := table.allocated empty
  obtain ⟨s2,r1,h2,ptr⟩ := locateTrailer e h1 base
  obtain ⟨s3,r2,h3⟩ := locateArray e h2 ptr layout
  obtain ⟨scope,fixed,eq,t,r3,done⟩ := walk e h3 rows count ranges fit
  exact ⟨(sentBaseScope e).append ((trailerScope e).append ((arrayScope e layout).append scope)),
    fixed,eq,t,r0.append (r1.append (r2.append r3)),done⟩

def afterLargest (a : Invocation) (q : Request) (k : SpaceID) :=
  (decision a.b q k (bytes a a.initial)).update a.b (bytes a a.initial) k

def beforeRecordsLog (α : Type) (a : Invocation) (q : Request) (k : SpaceID)
    (rs : List Range) (rows : List Receipt) :=
  largestLog α a k (decision a.b q k (bytes a a.initial)) ++
    (historyLog a.b q rs rows (afterLargest a q k)).map Observation.step

theorem beforeRecords (e : Loaded l a) (z : SpaceImage a) (rest : Children RAMMachine)
    (input : Arguments a.b (bytes a a.initial) q) (nonempty : q.count ≠ 0)
    (fit : 16 ≤ a.b.rangeExtent) (k : SpaceID) (first : k.call = .choose)
    (key : q.space = k.value) (ranges : Ranges a.b q (bytes a a.initial) 0 rs)
    {rows : List Receipt} (table : Table a.b (afterLargest a q k) rows) :
    let m := bytes a a.initial
    let d := decision a.b q k m
    let u := afterLargest a q k
    let mem := markRows q.space rs u (historyBase a.b u) rows
    let result := scanReceipts q.space (largest a.b m) rs rows ⟨d.flags,none⟩
    Ranges a.b q mem 0 rs ∧ largest a.b mem = largest a.b m ∧
    ∃ t, Route engine .linuxRV a.b (spaceChildren a rest) (beforeRecordsLog rest.Log a q k rs rows) a.initial t ∧
      Sweep l a q k m mem result t 272 := by
  obtain ⟨s,path,h⟩ := beforeHistory e z rest input nonempty fit k first key
  obtain ⟨next,top⟩ := afterDecision e.geometry k (decision a.b q k (bytes a a.initial)) ranges fit
  obtain ⟨scope,fixed,eq,t,run,done⟩ := scanTable e h.sweep table next fit
  rw [top] at done
  exact ⟨fixed,eq.trans top,t,.append path (.block run scope),done⟩

end Quic.OnAck.RISCV64
