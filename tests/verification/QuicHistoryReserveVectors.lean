import Reference.QuicHistoryReserve

open Quic.HistoryReserve

private def ring (eligible : Bool) : List Endpoint :=
  [⟨19,true,false⟩, ⟨25,false,true⟩, ⟨30,eligible,true⟩, ⟨50,true,eligible⟩]

private def entry (i t : Nat) : Entry := ⟨300+i,t,i%3,i == 4 || i == 6⟩

private def entries : List Entry :=
  [9,19,20,25,30,30,31,40,50,65].zipIdx.map fun (t,i) => entry i t

private def suffixEntries := [entry 4 30,entry 5 30,entry 6 31,entry 7 40,entry 8 50,entry 9 65]

private def check (h : History) (r : List Endpoint) (n : Nat) (order : Option Nat)
    (expected : Option History) : IO Unit := do
  let actual := reserve h r n order
  unless actual == expected do
    throw <| IO.userError s!"reserve {n} order {order} got {repr actual}, expected {repr expected}"

def main : IO Unit := do
  let r := ring true
  check ⟨0,[]⟩ r 0 none (some ⟨0,[]⟩)
  check ⟨0,[]⟩ r 10 (some 8) (some ⟨10,[]⟩)
  let full : History := ⟨10,entries⟩
  check full r 2000 none none
  check full r (2^64-1) none none
  let compacted : History := ⟨10,suffixEntries⟩
  check full r 3 none (some compacted)
  check compacted r 4 none (some compacted)
  let grown : History := ⟨20,suffixEntries⟩
  check compacted r 8 (some 9) (some grown)
  check grown (ring false) 17 none (some ⟨20,[]⟩)
  check ⟨20,[entry 0 65]⟩ [] 20 none (some ⟨20,[]⟩)
  IO.println "PASS history reserve reference vectors (9 calls)"
