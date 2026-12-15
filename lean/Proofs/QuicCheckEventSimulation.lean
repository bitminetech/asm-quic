import Proofs.QuicCheckEventPublic

namespace Quic.CheckEvent
open Quic.Slot.Registered (Obs)
open Quic.Put24.Contract (Profile)
open Quic.SetLossTimer.RFC9002 (Prefix)

inductive Point where
  | test (g : Gate)
  | last (e : Exit)

structure Blocks where
  start : List Obs
  test : Gate → List Obs
  last : Exit → List Obs
  startBound : start.length ≤ 2
  testBound : ∀ g, (test g).length ≤ 4
  lastBound : ∀ e, (last e).length ≤ 24

def routeLog (b : Blocks) : Plan → List Obs
  | .finish e => b.last e
  | .step g xs => b.test g ++ routeLog b xs

variable {p : Profile} (m : Model p) (c : m.Call) (b : Blocks)

def Finished (t : m.State) (v : Word) : Prop :=
  m.abi c t ∧ m.frame c t ∧ m.stop c t ∧ m.status t = some status ∧
    m.word c t (args m c).output = v

def Branch (atPoint : Point → m.State → Prop) (g : Gate) (dest : Point) :=
  ∀ {s}, atPoint (.test g) s → ∃ t, m.route c s (b.test g) t ∧ atPoint dest t

structure Simulation where
  atPoint : Point → m.State → Prop
  append : ∀ {s t u es fs}, m.route c s es t → m.route c t fs u → m.route c s (es++fs) u
  progress : ∀ {s t es}, m.route c s es t → Prefix (m.advance c) (m.stop c) s t
  enter : ∃ s, m.route c (m.initial c) b.start s ∧ atPoint (.test .room) s
  finish : ∀ {s e}, atPoint (.last e) s →
    ∃ t, m.route c s (b.last e) t ∧ Finished m c t (e.value (fields m c))
  room : Branch m c b atPoint .room
    (if 16 ≤ (args m c).count then (.test .size) else (.last .bad))
  size : Branch m c b atPoint .size
    (if 16 ≤ (fields m c 0).toNat then (.test .aligned) else (.last .bad))
  aligned : Branch m c b atPoint .aligned
    (if (fields m c 0).toNat % 8 = 0 then (.test .fits) else (.last .bad))
  fits : Branch m c b atPoint .fits
    (if (fields m c 0).toNat ≤ (args m c).count then (.test .k1) else (.last .bad))
  k1 : Branch m c b atPoint .k1
    (if (fields m c 8).toNat = 1 then (.test .datagram) else (.test .k2))
  k2 : Branch m c b atPoint .k2
    (if (fields m c 8).toNat = 2 then (.test .dial) else (.test .k3))
  k3 : Branch m c b atPoint .k3
    (if (fields m c 8).toNat = 3 then (.test .openSize) else (.test .k4))
  k4 : Branch m c b atPoint .k4
    (if (fields m c 8).toNat = 4 then (.test .write) else (.test .k5))
  k5 : Branch m c b atPoint .k5
    (if (fields m c 8).toNat = 5 then (.test .closeSize) else (.test .k6))
  k6 : Branch m c b atPoint .k6
    (if (fields m c 8).toNat = 6 then (.test .code) else (.test .k7))
  k7 : Branch m c b atPoint .k7
    (if (fields m c 8).toNat = 7 then (.test .code) else (.last .unknown))
  datagram : Branch m c b atPoint .datagram
    (if 64 ≤ (fields m c 0).toNat then (.test .count) else (.last .bad))
  count : Branch m c b atPoint .count
    (if (fields m c 56).toNat < 65536 then (.test .payload) else (.last .bad))
  payload : Branch m c b atPoint .payload
    (if 64 + (fields m c 56).toNat ≤ (fields m c 0).toNat then (.last .addr24) else (.last .bad))
  dial : Branch m c b atPoint .dial
    (if (fields m c 0).toNat = 120 then (.test .peer) else (.last .bad))
  peer : Branch m c b atPoint .peer
    (if (fields m c 64).toNat ≤ 48 then (.last .addr32) else (.last .bad))
  openSize : Branch m c b atPoint .openSize
    (if (fields m c 0).toNat = 32 then (.last .opened) else (.last .bad))
  write : Branch m c b atPoint .write
    (if 32 ≤ (fields m c 0).toNat then (.test .length) else (.last .bad))
  length : Branch m c b atPoint .length
    (if (fields m c 24).toNat ≤ (fields m c 0).toNat - 32 then (.last .written) else (.last .bad))
  closeSize : Branch m c b atPoint .closeSize
    (if (fields m c 0).toNat = 24 then (.last .closed) else (.last .bad))
  code : Branch m c b atPoint .code
    (if (fields m c 0).toNat = 32 then (.test .badCode) else (.last .bad))
  badCode : Branch m c b atPoint .badCode
    (if (fields m c 24).toNat < 2^62 then (.last .good) else (.last .bad))

variable {m c b} (sim : Simulation m c b)
namespace Simulation

def Runs (q : Point) (plan : Plan) (limit : Nat) :=
  ∀ {s}, sim.atPoint q s → ∃ t, m.route c s (routeLog b plan) t ∧
    Finished m c t (plan.value (fields m c)) ∧ (routeLog b plan).length ≤ limit

theorem last {e : Exit} {limit : Nat} (bound : 24 ≤ limit) :
    sim.Runs (.last e) (.finish e) limit := by
  intro s ready
  obtain ⟨t,path,out⟩ := sim.finish ready
  exact ⟨t,path,out, Nat.le_trans (b.lastBound e) bound⟩

theorem branch {g : Gate} {y n : Point} {yes no : Plan} {P : Prop} [Decidable P]
    {i j k : Nat} (step : Branch m c b sim.atPoint g (if P then y else n))
    (a : sim.Runs y yes i) (d : sim.Runs n no j) (iy : 4+i ≤ k) (jn : 4+j ≤ k) :
    sim.Runs (.test g) (.step g (if P then yes else no)) k := by
  intro s ready
  obtain ⟨t,path,next⟩ := step ready
  have fit := b.testBound g
  by_cases h : P
  · rw [if_pos h] at next ⊢
    obtain ⟨u,right,out,len⟩ := a next
    exact ⟨u,sim.append path right,out,by rw [routeLog,List.length_append];omega⟩
  · rw [if_neg h] at next ⊢
    obtain ⟨u,right,out,len⟩ := d next
    exact ⟨u,sim.append path right,out,by rw [routeLog,List.length_append];omega⟩

theorem runBadCode : sim.Runs (.test .badCode)
    (planBadCode (args m c).count (fields m c)) 28 := by
  unfold planBadCode
  exact sim.branch sim.badCode (sim.last (limit := 24) (by decide)) (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runCode : sim.Runs (.test .code)
    (planCode (args m c).count (fields m c)) 32 := by
  unfold planCode
  exact sim.branch sim.code sim.runBadCode (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runCloseSize : sim.Runs (.test .closeSize)
    (planCloseSize (args m c).count (fields m c)) 28 := by
  unfold planCloseSize
  exact sim.branch sim.closeSize (sim.last (limit := 24) (by decide)) (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runLength : sim.Runs (.test .length)
    (planLength (args m c).count (fields m c)) 28 := by
  unfold planLength
  exact sim.branch sim.length (sim.last (limit := 24) (by decide)) (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runWrite : sim.Runs (.test .write)
    (planWrite (args m c).count (fields m c)) 32 := by
  unfold planWrite
  exact sim.branch sim.write sim.runLength (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runOpenSize : sim.Runs (.test .openSize)
    (planOpenSize (args m c).count (fields m c)) 28 := by
  unfold planOpenSize
  exact sim.branch sim.openSize (sim.last (limit := 24) (by decide)) (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runPeer : sim.Runs (.test .peer)
    (planPeer (args m c).count (fields m c)) 28 := by
  unfold planPeer
  exact sim.branch sim.peer (sim.last (limit := 24) (by decide)) (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runDial : sim.Runs (.test .dial)
    (planDial (args m c).count (fields m c)) 32 := by
  unfold planDial
  exact sim.branch sim.dial sim.runPeer (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runPayload : sim.Runs (.test .payload)
    (planPayload (args m c).count (fields m c)) 28 := by
  unfold planPayload
  exact sim.branch sim.payload (sim.last (limit := 24) (by decide)) (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runCount : sim.Runs (.test .count)
    (planCount (args m c).count (fields m c)) 32 := by
  unfold planCount
  exact sim.branch sim.count sim.runPayload (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runDatagram : sim.Runs (.test .datagram)
    (planDatagram (args m c).count (fields m c)) 36 := by
  unfold planDatagram
  exact sim.branch sim.datagram sim.runCount (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runK7 : sim.Runs (.test .k7)
    (planK7 (args m c).count (fields m c)) 36 := by
  unfold planK7
  exact sim.branch sim.k7 sim.runCode (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runK6 : sim.Runs (.test .k6)
    (planK6 (args m c).count (fields m c)) 40 := by
  unfold planK6
  exact sim.branch sim.k6 sim.runCode sim.runK7 (by decide) (by decide)

theorem runK5 : sim.Runs (.test .k5)
    (planK5 (args m c).count (fields m c)) 44 := by
  unfold planK5
  exact sim.branch sim.k5 sim.runCloseSize sim.runK6 (by decide) (by decide)

theorem runK4 : sim.Runs (.test .k4)
    (planK4 (args m c).count (fields m c)) 48 := by
  unfold planK4
  exact sim.branch sim.k4 sim.runWrite sim.runK5 (by decide) (by decide)

theorem runK3 : sim.Runs (.test .k3)
    (planK3 (args m c).count (fields m c)) 52 := by
  unfold planK3
  exact sim.branch sim.k3 sim.runOpenSize sim.runK4 (by decide) (by decide)

theorem runK2 : sim.Runs (.test .k2)
    (planK2 (args m c).count (fields m c)) 56 := by
  unfold planK2
  exact sim.branch sim.k2 sim.runDial sim.runK3 (by decide) (by decide)

theorem runK1 : sim.Runs (.test .k1)
    (planK1 (args m c).count (fields m c)) 60 := by
  unfold planK1
  exact sim.branch sim.k1 sim.runDatagram sim.runK2 (by decide) (by decide)

theorem runFits : sim.Runs (.test .fits)
    (planFits (args m c).count (fields m c)) 64 := by
  unfold planFits
  exact sim.branch sim.fits sim.runK1 (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runAligned : sim.Runs (.test .aligned)
    (planAligned (args m c).count (fields m c)) 68 := by
  unfold planAligned
  exact sim.branch sim.aligned sim.runFits (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runSize : sim.Runs (.test .size)
    (planSize (args m c).count (fields m c)) 72 := by
  unfold planSize
  exact sim.branch sim.size sim.runAligned (sim.last (limit := 24) (by decide)) (by decide) (by decide)

theorem runRoom : sim.Runs (.test .room)
    (planRoom (args m c).count (fields m c)) 76 := by
  unfold planRoom
  exact sim.branch sim.room sim.runSize (sim.last (limit := 24) (by decide)) (by decide) (by decide)

end Simulation
end Quic.CheckEvent
