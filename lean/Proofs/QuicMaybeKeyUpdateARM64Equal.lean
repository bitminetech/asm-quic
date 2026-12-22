import Proofs.QuicMaybeKeyUpdateARM64Return

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.ExpandLabel.ARM64 (OS)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.NextRxKeys.ARM64 (wordRead)

set_option maxRecDepth 25000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u v x y : State} {os : OS} {k : Nat}

open Quic.PhaseStart.ARM64 (runTimer)
attribute [local irreducible] Post

theorem equal (os : OS) (base : Address) : EqualAt os base := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  have sp := pub.1
  have conn := pub.2.1
  have st := pub.2.2.1
  have gateEq := pub.2.2.2.2.1
  have same : pathLog base s = pathLog base t := by unfold pathLog;rw [sp,conn,st,gateEq]
  have stackEq : stack s = stack t := by rw [stack,stack,sp]
  by_cases yes : due (control s)
  case neg =>
    have no : ¬due (control t) := gateEq ▸ yes
    refine ⟨_,skip e yes,?_⟩
    rw [show shortLog base s = shortLog base t by unfold shortLog;rw [same,stackEq]]
    exact skip f no
  have yes' : due (control t) := gateEq ▸ yes
  obtain ⟨a,p,r,left⟩ := prepare e g yes
  obtain ⟨b,p',r',right⟩ := prepare f j yes'
  obtain ⟨log,⟨u,exec,k,m⟩,⟨u',exec',k',m'⟩⟩ :=
    Quic.KeyUpdate.ARM64.equalSustained os (updatePC base) a b left right (r.public r' e f pub)
  have h := r.changed e exec k m
  have h' := r'.changed f exec' k' m'
  obtain ⟨v,q,c⟩ := startTimer e h
  obtain ⟨v',q',c'⟩ := startTimer f h'
  obtain ⟨x,l,w⟩ := runTimer (c.entry e g h)
  obtain ⟨x',l',w'⟩ := runTimer (c'.entry f j h')
  have time := timerPair c c' e f pub h h' w w'
  have head : front base s = front base t := by unfold front;rw [same]
  refine ⟨_,active e yes p r exec h q c w,?_⟩
  rw [head,stackEq,time]
  exact active f yes' p' r' exec' h' q' c' w'

#print axioms equal
end Quic.MaybeKeyUpdate.ARM64
