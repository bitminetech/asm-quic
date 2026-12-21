import Proofs.QuicOnAckARM64Walk

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def historyLog (p : Profile) (b : Buffers) (q : Request) (rs : List Range) (rows : List Receipt) (u : Bytes) :=
  if sent b u = 0 then sentBaseLog b else
    sentBaseLog b ++ (trailerLog b ++ (arrayLog b (trailer b u) ++
      walkLog p b q rs (largest b u) (historyBase b u) rows))

theorem historyBound (p : Profile) (b : Buffers) (q : Request) (rs : List Range) (rows : List Receipt) (u : Bytes) :
    (historyLog p b q rs rows u).length ≤ 14 + rows.length * (29+12*rs.length) := by
  have bound := walkBound p b q rs (largest b u) (historyBase b u) rows
  unfold historyLog
  split <;> simp only [List.length_append,sentBaseLog,trailerLog,arrayLog,List.length_cons,List.length_nil] <;> omega

theorem scanTable (e : Loaded l a) (h : Sweep a q k m u z s 164) {rows : List Receipt}
    (table : Table a.b u rows) (ranges : Ranges a.b q u 0 rs) (fit : 16 ≤ a.b.rangeExtent) :
    let log := historyLog os.profile a.b q rs rows u
    let mem := markRows q.space rs u (historyBase a.b u) rows
    let result := scanReceipts q.space (largest a.b u) rs rows z
    Scoped os.profile a.b log ∧ Ranges a.b q mem 0 rs ∧ largest a.b mem = largest a.b u ∧
    ∃ t, Path engine os.profile a.b log s t ∧ Sweep a q k m mem result t 320 := by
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

def afterLargest (a : Invocation os) (q : Request) (k : SpaceID) :=
  (decision a.b q k (bytes a.initial.mem)).update a.b (bytes a.initial.mem) k

def beforeRecordsLog (α : Type) (a : Invocation os) (q : Request) (k : SpaceID)
    (rs : List Range) (rows : List Receipt) :=
  largestLog α a k (decision a.b q k (bytes a.initial.mem)) ++
    (historyLog os.profile a.b q rs rows (afterLargest a q k)).map Observation.step

theorem beforeRecords (e : Loaded l a) (z : SpaceImage a) (rest : Children Arm64.State)
    (input : Arguments a.b (bytes a.initial.mem) q) (nonempty : q.count ≠ 0)
    (fit : 16 ≤ a.b.rangeExtent) (k : SpaceID) (first : k.call = .choose)
    (key : q.space = k.value) (ranges : Ranges a.b q (bytes a.initial.mem) 0 rs)
    {rows : List Receipt} (table : Table a.b (afterLargest a q k) rows) :
    let m := bytes a.initial.mem
    let d := decision a.b q k m
    let u := afterLargest a q k
    let mem := markRows q.space rs u (historyBase a.b u) rows
    let result := scanReceipts q.space (largest a.b m) rs rows ⟨d.flags,none⟩
    Ranges a.b q mem 0 rs ∧ largest a.b mem = largest a.b m ∧
    ∃ t, Route engine os.profile a.b (spaceChildren a rest) (beforeRecordsLog rest.Log a q k rs rows) a.initial t ∧
      Sweep a q k m mem result t 320 := by
  obtain ⟨s,path,h⟩ := beforeHistory e z rest input nonempty fit k first key
  obtain ⟨next,top⟩ := afterDecision e.geometry k (decision a.b q k (bytes a.initial.mem)) ranges fit
  obtain ⟨scope,fixed,eq,t,run,done⟩ := scanTable e h.sweep table next fit
  rw [top] at done
  exact ⟨fixed,eq.trans top,t,.append path (.block run scope),done⟩

end Quic.OnAck.ARM64
