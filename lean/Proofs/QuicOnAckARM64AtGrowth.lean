import Expected.QuicOnAckARM64AtGrowth
import Proofs.QuicOnAckARM64PrepareGrowth
import Proofs.QuicOnAckARM64GrowthUnique
import Proofs.QuicOnAckGrowthLink
import Proofs.QuicOnAckARM64Launch

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt} {q : Request}

structure AtGrowth (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (row : Receipt)
    (s : Arm64.State) : Prop extends Launched a m (growthSlots os.profile row slots) .grow s where
  args : GrowthRegs a s

theorem enterGrowth (e : Loaded l a) (h : Active a q s (callOffset .grow))
    (bank : Installed os.profile a.b m (bytes s.mem) (growthSlots os.profile row slots))
    (args : GrowthRegs a s) :
    let t := invoke a.b .grow s
    Path engine os.profile a.b [callEvent a.b .grow] s t ∧ AtGrowth a m slots row t := by
  intro t
  have start := launch .grow e h bank
  exact ⟨start.1,start.2,⟨args.conn,args.sent,args.size,args.flag⟩⟩

open Quic.StreamFree.Registered (readsImage)

theorem AtGrowth.linked (h : AtGrowth a m slots row s) (e : Loaded l a) :
    CCAckedRFC.Registered.LinkedCall os.profile (a.calls (Call.grow.index os.profile)) s.mem.read8 (growthPtr a.b) := by
  have im : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (h.frame.text e).linked
  exact growthLinked e.geometry e.incoming.1 e.located e.link im

end Quic.OnAck.ARM64
