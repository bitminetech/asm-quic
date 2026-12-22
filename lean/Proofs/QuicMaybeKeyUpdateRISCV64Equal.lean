import Proofs.QuicMaybeKeyUpdateRISCV64Return

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (writable Outside Framed Covers)
open Quic.NextRxKeys.RISCV64 (wordRead)
variable {i j k n off : Nat} {v x y : RAMMachine} {z w : Address}

attribute [local irreducible] Post
open Quic.PhaseStart.RISCV64 (runTimer)

theorem equal (base : Address) : EqualAt base := by
  rintro p s t ra rb ⟨e,g⟩ ⟨f,j⟩ pub
  have sp := pub.1
  have connEq := pub.2.1
  have st := pub.2.2.1
  have gateEq := pub.2.2.2.2.1
  have stackEq : stack s = stack t := by rw [stack,stack,sp]
  have same : pathLog p base s = pathLog p base t := by unfold pathLog;rw [stackEq,connEq,st,gateEq]
  by_cases yes : due (control p s)
  case neg =>
    have no : ¬due (control p t) := gateEq ▸ yes
    refine ⟨_,skip e yes,?_⟩
    rw [show shortLog p base s = shortLog p base t by unfold shortLog;rw [same,stackEq]]
    exact skip f no
  have yes' : due (control p t) := gateEq ▸ yes
  obtain ⟨a,path,r,left⟩ := prepare e g yes
  obtain ⟨b,path',r',right⟩ := prepare f j yes'
  obtain ⟨log,run,run'⟩ :=
    Quic.KeyUpdate.RISCV64.equal (updatePC base) p a b ra rb left right (r.public r' e f pub)
  obtain ⟨u,exec⟩ := actual run
  obtain ⟨u',exec'⟩ := actual run'
  have h := r.changed e exec
  have h' := r'.changed f exec'
  obtain ⟨v,q,c⟩ := startTimer e h
  obtain ⟨v',q',c'⟩ := startTimer f h'
  obtain ⟨ram⟩ := (g.phase v c.frame).leaf
  obtain ⟨ram'⟩ := (j.phase v' c'.frame).leaf
  obtain ⟨x,l,w⟩ := runTimer (c.entry e g) ram
  obtain ⟨x',l',w'⟩ := runTimer (c'.entry f j) ram'
  have time := timerPair c c' e f pub r r' h h' w w'
  have head : front p base s = front p base t := by unfold front;rw [same]
  refine ⟨_,active e g yes path r exec h q c w,?_⟩
  rw [head,stackEq,time]
  exact active f j yes' path' r' exec' h' q' c' w'

#print axioms equal
end Quic.MaybeKeyUpdate.RISCV64
