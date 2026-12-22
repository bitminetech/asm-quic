import Expected.QuicInitialDeriveARM64Outcome
import Proofs.QuicInitialDeriveARM64Pair

namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}

def keyAt (base : Address) (s t : State) (side : Side) :=
  collect t.mem.read8 (spot s 1632) 32 = secret (input (pointers base s) (count s) s.mem.read8) side

structure Issued (base : Address) (s t : State) (ra : Nat) (done : List UInt8) : Prop where
  live : t.status = .Running
  sp : t.sp = work s
  link : reg t 30 = atByte base ra
  dst : reg t 20 = reg s 0
  stable : Stable s t.mem
  progress : Progress (bottom s) 1904 (pointers base s) s.mem.read8 t.mem.read8 done
  seed : Quic.ExpandLabel.collect t.mem.read8 (spot s 1600) 32 =
    InitialDerive.initial (input (pointers base s) (count s) s.mem.read8)

structure ForExpand (base : Address) (s t : State) (side : Side) (ra : Nat) (done : List UInt8) : Prop
    extends Issued base s t ra done where
  pc : t.pc = expandPC base
  args : Quic.ExpandLabel.ARM64.pointers t =
    InitialDerive.expand (pointers base s) (spot s 1600) (spot s 1632) side

structure ForDerive (base : Address) (s t : State) (side : Side) (ra : Nat) (done : List UInt8) : Prop
    extends Issued base s t ra done where
  pc : t.pc = derivePC base
  args : Quic.DeriveKeys.ARM64.pointers (derivePC base) t =
    InitialDerive.derive (pointers base s) (spot s 1632) side
  key : keyAt base s t side

theorem Issued.available (h : Issued base s t ra done) (e : Entry os base s) : Available s t :=
  ⟨h.sp,h.live,h.stable.keep.perm,fun _ sep => h.stable.clearRead e sep⟩

end Quic.InitialDerive.ARM64
