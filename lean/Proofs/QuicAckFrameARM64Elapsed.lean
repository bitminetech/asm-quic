import Proofs.QuicAckFrameARM64Space

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

variable {bs : List UInt8}
def clockLog (b : Buffers) : List Event :=
  [⟨b.entry + 188,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry + 192,4,[(.read,b.space+32,8)]⟩,
   ⟨b.entry + 196,4,[]⟩,
   ⟨b.entry + 200,4,[]⟩]

def elapsedLog (b : Buffers) (_x : Input) := clockLog b

theorem elapsedStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p47 : At a s 188) (q : Accum a x 0 n bs s) :
    ∃ t, Runs a (elapsedLog a.b x) s t ∧ At a t 204 ∧
      Accum a x 0 n bs t ∧ reg t 1 = (BitVec.ofNat 64 (elapsed x)) := by
  have stable : Stable os.profile a.b (bytes s.mem) (original a) := fun y hy => p47.frame.outside y hy
  have g := e.geometry
  have clock := h.clockWord g stable
  have recv := h.receivedWord g stable

  have now : s.mem.read64 (reg s 20 + 8) = BitVec.ofNat 64 x.now := by
    rw [q.cursor.request,read_word _ _ clock.fit,clock.value]
  have time : s.mem.read64 (reg s 21 - 48) = BitVec.ofNat 64 x.received := by
    rw [q.cursor.slot,receivedAddress,read_word _ _ recv.fit,recv.value]
  have read : s.mem.canRead (reg s 20+8) 8 = true := by
    rw [q.cursor.request]
    exact Framed.read e p47.frame _ _ clock.scope
  have read' : s.mem.canRead (reg s 21 - 48) 8 = true := by
    rw [q.cursor.slot,receivedAddress]
    exact Framed.read e p47.frame _ _ recv.scope
  let u48 := opf9400689 s
  have r47 := site47 e p47 read
  have p48 : At a u48 192 := by
    refine ⟨?_,p47.live,p47.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p47.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u49 := opf85d02aa u48
  have r48 := site48 e p48 read'
  have p49 : At a u49 196 := by
    refine ⟨?_,p48.live,p48.frame⟩
    change u48.pc + BitVec.ofNat 64 4 = _
    rw [p48.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u50 := opeb0a0121 u49
  have r49 := site49 e p49
  have p50 : At a u50 200 := by
    refine ⟨?_,p49.live,p49.frame⟩
    change u49.pc + BitVec.ofNat 64 4 = _
    rw [p49.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u51 := op9a8133e1 u50
  have r50 := site50 e p50
  have p51 : At a u51 204 := by
    refine ⟨?_,p50.live,p50.frame⟩
    change u50.pc + BitVec.ofNat 64 4 = _
    rw [p50.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have path := r47.append (r48.append (r49.append (r50)))
  have slot : reg u48 21 = rangeAt a.b 0 := q.cursor.slot
  simp only [observe,q.cursor.request,slot,receivedAddress] at path
  refine ⟨u51,path,p51,q.same rfl rfl rfl rfl (by
    intro j hi
    change ((((s.regs.write 9 _).write 10 _).write 1 _).write 1 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 9 by bv_omega),
      if_neg (show j ≠ 10 by bv_omega),
      if_neg (show j ≠ 1 by bv_omega)]),?_⟩
  let a := s.mem.read64 (reg s 20+8)
  let b := s.mem.read64 (reg s 21-48)
  change (if ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2
    then 0 else (AddWithCarry64 a (~~~b) true).1) = _
  unfold a b
  rw [now,time,elapsedResult h.valid]

theorem clockScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped os.profile a.b (clockLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold clockLog
  refine Scoped.cons (g.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) (singleAccess ((h.clockWord g (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) (singleAccess ((h.receivedWord g (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem elapsedScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped os.profile a.b (elapsedLog a.b x) := clockScope e h

end Quic.AckFrame.ARM64
