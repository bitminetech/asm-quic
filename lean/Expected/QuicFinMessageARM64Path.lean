import Expected.QuicFinMessageARM64Program
import Expected.QuicRandomARM64Entry
namespace Quic.FinMessage.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.HeapFree.Registered (Event)

inductive Path (base : Address) : State → List Event → State → Prop
  | done (s) : Path base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 25) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Path base ((program base).evalInst i s) tail t) :
      Path base s (observe base k s :: tail) t

end Quic.FinMessage.ARM64
