import Reference.QuicOnAckBatch

open Quic.OnAck

private def word (n : Nat) := BitVec.ofNat 64 n
private def bit (b : Bool) := if b then 1 else 0
private def csv (xs : List Nat) := String.intercalate "," (xs.map (fun n => toString n ++ "ULL"))
private def noneTime := Quic.DetectLoss.timerNone
private def encode (v : Option Nat) := v.getD noneTime
private def conn := 1480
private def base := 8208
private def cap := 8
private def hist := 10256

private def spans (mode offset : Nat) : List Range :=
  let rows : List (Nat × Nat) := match mode with
    | 0 => []
    | 1 => [(0,0)]
    | 2 => [(0,4)]
    | 3 => [(5,5),(1,2)]
    | 4 => [(4,4),(2,2),(0,0)]
    | 5 => [(5,5)]
    | 6 => [(4,4)]
    | 7 => [(5,5),(0,0)]
    | 8 => [(1,1)]
    | 9 => [(3,3)]
    | 10 => [(4,5),(0,2)]
    | 11 => [(3,5)]
    | 12 => [(1,5)]
    | 13 => [(0,5)]
    | 14 => [(4,4),(1,1)]
    | _ => [(0,0)]
  rows.map fun (lo,hi) => ⟨offset+lo,offset+hi⟩

private def emitCase (i : Nat) : IO Unit := do
  let mode := i % 16
  let sp := i / 16 % 3
  let n := i / 48
  let start := [0,2^32+11,2^62-6,0][n%4]!
  let now := 100000 + n*873
  let delay := [0,100,2500,noneTime][(n/2 + mode)%4]!
  let ack : Ack := ⟨sp,spans mode start,word delay⟩
  let head := (i+3*n)%cap
  let role := n%2
  let confirmed := n/2%2 == 1
  let idle := n/4%2 == 1
  let flags := 8*bit confirmed + 262144*bit idle + (if n%3 = 0 then 32 else 0)
  let rx := if n%5 = 1 then 200 else 4096
  let history : List Retained := (List.range 6).map fun k =>
    let q := if k = 3 && n%2 == 0 then (sp+1)%3 else sp
    let sent := if n%4 == 0 then now-500 else if n%4 == 1 then now-1000+200*k
      else if n%4 == 2 then now-95000+18000*k else now-6000+1000*k
    let prior := (k == 5 && n%3 == 2) || (k == 0 && mode == 15)
    ⟨⟨q,start+k,sent,prior⟩, k == 5 && n%3 != 1 || k == 2 && n%4 == 2⟩
  let ring := (history.take 5).map fun h =>
    SentPacket.mk ⟨h.row.space,h.row.number,h.row.timeSent,true,!h.nonEliciting⟩
      (if h.row.number == start+1 then 1200 else 980)
  let count := if mode == 1 || mode == 5 || mode == 15 then 0 else ring.length
  let live := (ring.take count).filter fun s => !(mode == 8 && s.packet.number == start)
  let largest := fun j => if j == 1 && n%7 == 2 then some 0
    else if j == sp && mode == 15 then some start else none
  let eliciting := fun j => (live.filter fun s => s.packet.ackEliciting && s.packet.space == j).length
  let last := fun j => word (encode (((live.filter fun s =>
    s.packet.ackEliciting && s.packet.space == j).getLast?).map (·.packet.timeSent)))
  let estimate : Quic.RTTSample.Estimator :=
    if n%3 == 0 then ⟨0,-1,333000,166500,-1⟩ else ⟨2000,1300,2100,480,1⟩
  let window : Quic.CCAcked.CongestionState :=
    ⟨12000,if n%3 == 1 then 10000 else -1,if n%7 == 6 then word (now-150) else 0⟩
  let before : State := ⟨largest,live,history.map Retained.row,(live.map (·.bytes)).sum,
    eliciting,fun _ => none,estimate,window,1600,n%6,role == 1,confirmed,idle⟩
  let result := process before now ack history
  let after := result.state
  let timer := if result.effects.contains .retime then
      (scheduled after 2 (word flags) (word rx) 1200 (word now) last).toNat else 12345
  let tidy := result.effects.contains (.detectLoss sp)
  let still := fun ix => match (ring.take count)[(ix+cap-head)%cap]? with
    | none => false
    | some s => after.sent.contains s
  let next := if tidy then Quic.RingTidy.nextHead still cap head count else head
  let left := if tidy then Quic.RingTidy.nextCount still cap head count else count
  let fixed := fun (d v : Nat) => (d,v,v)
  let change := fun (d a b : Nat) => (conn+d,a,b)
  let referenced := fun s : SentPacket => s.packet.space == 2 && s.packet.ackEliciting && n%2 == 0
  let resend := result.effects.any fun e => match e with
    | .removeLost s => referenced s
    | _ => false
  let fields := [fixed 0 12288,fixed 208 now,fixed 912 conn,fixed 920 1,fixed 928 4000,fixed 936 0,
    fixed 944 8192,fixed 952 4096,fixed 960 4096,fixed 8192 11,fixed 10240 11,
    fixed conn (2^32+1),fixed (conn+8) 2,fixed (conn+16) role,change 72 flags (flags + 128*bit resend),
    fixed (conn+2096) 1600,fixed (conn+2192) base,fixed (conn+2200) cap,
    change 2208 head next,change 2216 count left,change 2224 before.bytesInFlight after.bytesInFlight,
    change 2232 window.window.toNat after.congestion.window.toNat,
    change 2240 window.threshold.toNat after.congestion.threshold.toNat,
    change 2248 window.recovery.toNat after.congestion.recovery.toNat,
    change 2256 estimate.latest.toNat after.rtt.latest.toNat,
    change 2264 estimate.minimum.toNat after.rtt.minimum.toNat,
    change 2272 estimate.smoothed.toNat after.rtt.smoothed.toNat,
    change 2280 estimate.variance.toNat after.rtt.variance.toNat,
    change 2288 estimate.first.toNat after.rtt.first.toNat,
    change 2296 before.ptoCount after.ptoCount,change 2304 12345 timer,
    fixed (conn+2352) rx,fixed (conn+2360) 1200,fixed (base+128*cap) hist,
    fixed (base+128*cap+8) 8,fixed (base+128*cap+16) history.length]
  let spaces := (List.range 3).flatMap fun j =>
    let d := 344 + 496*j
    [change (d+16) (encode (largest j)) (encode (after.largestAcked j)),
     change (d+56) noneTime (Quic.DetectLoss.encodeLossTime (after.lossTime j)),
     fixed (conn+d+64) (last j).toNat,change (d+488) (eliciting j) (after.ackElicitingInFlight j)]
  let records := (ring.take count).zipIdx.flatMap fun (s,k) =>
    let d := base+128*((head+k)%cap)
    let info := 2^32*bit (referenced s) + s.bytes + 65536*s.packet.space + 2^24*(4+2*bit s.packet.ackEliciting)
    [fixed d s.packet.number,fixed (d+8) s.packet.timeSent,
      (d+16,info+2^24*bit (live.contains s),info+2^24*bit (after.sent.contains s))] ++
      (if referenced s then [fixed (d+24) 3,fixed (d+32) 0] else [])
  let rows := (history.zip after.history).zipIdx.flatMap fun ((h,out),k) =>
    let d := hist+24*k
    let bits := h.row.space + 8*bit h.nonEliciting
    [fixed d h.row.number,fixed (d+8) h.row.timeSent,
     (d+16,bits+4*bit h.row.acknowledged,bits+4*bit out.acknowledged)]
  let data := fields ++ spaces ++ records ++ rows
  let pairs := ack.ranges.flatMap fun r => [r.smallest,r.largest]
  IO.println ("{{" ++ csv [conn,sp,ack.ranges.length,delay] ++ "},{" ++
    csv (if pairs.isEmpty then [0] else pairs) ++ "}," ++ toString data.length ++ ",{" ++
    String.intercalate "," (data.map fun (d,a,b) => "{" ++ csv [d,a,b] ++ "}") ++ "}},")

def main : IO Unit := do
  IO.println "static const struct vector cases[] = {"
  for i in [:2304] do emitCase i
  IO.println "};"
