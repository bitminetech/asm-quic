import Proofs.QuicStreamFrameBranch

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (wordAt written subvalid subinside wordPreserved)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
    {v w : Address}

/-- Child stores below the caller's frame preserve every saved word,
    including local inputs that remain live across the call. -/
theorem Installed.below (bank : Installed p b m t slots)
    (hit : inside (b.scratch p) v 8) (low : v.toNat + 8 ≤ (b.fp p).toNat)
    (eq : u = written t v w) : Installed p b m u slots := by
  subst u
  refine ⟨?_,?_,bank.aligned⟩
  · intro x outside
    have no : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) := by
      intro h
      apply outside
      unfold Region.Contains
      unfold inside at hit
      omega
    simp only [written,Quic.HeapAlloc.Write.apply,no,if_false,bank.outside x outside]
  · intro d value mem
    have := (bank.aligned d value mem).2.1
    rw [wordPreserved _ _ _ _ (by omega),bank.value _ _ mem]

def gateInput (p : Profile) (b : Buffers) (word : Word) : MayElicit.Input :=
  ⟨.ofBitVec (word (b.connection + 2216)), .ofBitVec (word (b.connection + 2200)),
   .ofBitVec (word (b.connection + 2224)), .ofBitVec (word (b.connection + 2232)),
   .ofBitVec (word (b.packet + 40)), .ofBitVec (word (b.packet + 40 + 8)),
   .ofBitVec (word (b.request + 40)), .ofBitVec (word (localPtr p b 112))⟩

def Views (word : Word) (m : Bytes) :=
  ∀ v : Address, v.toNat + 8 ≤ 2^64 → word v = wordAt m v

theorem Installed.gateInput_eq (bank : Installed p b m t slots) (g : Geometry p b)
    {prior current : Word} (fields : Inputs b prior)
    (original : Views prior m) (now : Views current t)
    (needs : (bodyStart p + 112,1) ∈ slots) :
    gateInput p b current = {b.q.gate with needsReference := 1} := by
  have conn (d : Nat) (fit : d + 8 ≤ 2240) :
      current (b.connection + BitVec.ofNat 64 d) = prior (b.connection + BitVec.ofNat 64 d) := by
    have insideConn := subinside g.connRange
      (inside_offset (subvalid g.state g.connRange) fit (by decide))
    have valid := subvalid g.state insideConn
    rw [now _ valid,original _ valid]
    exact sameWord g.state insideConn (fun _ => bank.input g (by simp [Buffers.inputs]))
  have packet (d : Nat) (fit : d + 8 ≤ 160) :
      current (b.packet + BitVec.ofNat 64 d) = prior (b.packet + BitVec.ofNat 64 d) := by
    have hit := inside_offset g.record fit (by decide)
    have valid : (b.packet + BitVec.ofNat 64 d).toNat + 8 ≤ 2^64 := subvalid g.record hit
    rw [now _ valid,original _ valid]
    exact sameWord g.record hit (fun _ => bank.record g)
  have space : current (b.request+40) = prior (b.request+40) := by
    have valid := subvalid g.args g.spaceRange
    rw [now _ valid,original _ valid]
    exact bank.argument g (d := 40) (by decide)
  have yes : current (localPtr p b 112) = 1 := by
    rw [now (localPtr p b 112) (subvalid g.scratch (bank.aligned _ _ needs).1)]
    exact bank.value _ _ needs
  have flags : current (b.packet+40) = b.q.gate.packetFlags.toBitVec :=
    (packet 40 (by decide)).trans fields.flags
  have used : current (b.packet+40+8) = b.q.gate.referenceCount.toBitVec := by
    rw [BitVec.add_assoc]
    exact (packet 48 (by decide)).trans fields.used
  have sent : current (b.connection+2216) = b.q.gate.sentCount.toBitVec :=
    (conn 2216 (by decide)).trans fields.sent
  have cap : current (b.connection+2200) = b.q.gate.sentCapacity.toBitVec :=
    (conn 2200 (by decide)).trans fields.capacity
  have flight : current (b.connection+2224) = b.q.gate.inFlight.toBitVec :=
    (conn 2224 (by decide)).trans fields.flight
  have window : current (b.connection+2232) = b.q.gate.congestionWindow.toBitVec :=
    (conn 2232 (by decide)).trans fields.window
  unfold gateInput
  rw [space,fields.space,yes,used,flags,sent,cap,flight,window]
  rfl

theorem sameKey {u v : MayElicit.Resources.Key}
    (areas : ∀ i, u.base i = v.base i) (ret : u.continuation = v.continuation) : u = v := by
  rcases u with ⟨a,x⟩
  rcases v with ⟨b,y⟩
  have h : a = b := funext areas
  have k : x = y := ret
  rw [h,k]

end Quic.StreamFrame.Registered
