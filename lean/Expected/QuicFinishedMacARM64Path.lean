import Expected.QuicFinishedMacARM64Program
import Expected.QuicRandomARM64Entry
namespace Quic.FinishedMac.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.HeapFree.Registered (Event)

inductive Path (win : Bool) (base : Address) : State → List Event → State → Prop
  | done (s) : Path win base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 77) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (program win base).fetchMem s.mem s.pc = some i)
      (rest : Path win base ((program win base).evalInst i s) tail t) :
      Path win base s (observe base k s :: tail) t

end Quic.FinishedMac.ARM64
