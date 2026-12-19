import Proofs.QuicTPWriteARM64Source

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def roleLog (b : Buffers) : List Event :=
  [⟨b.entry+560,4,[(.read,b.connection+16,8)]⟩,⟨b.entry+564,4,[]⟩]

theorem Cursor.role {m₀ : Bytes} (h : Cursor a m xs 560 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀) :
    ∃ t, Runs a (roleLog a.b) s t ∧ Scoped os.profile a.b (roleLog a.b) ∧
      Cursor a m xs (if x.server then 568 else 604) t := by
  have g := e.geometry
  have w := input.roleWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (roleLog a.b) := by
    unfold roleLog
    refine Scoped.cons (g.observed (d := 560) (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    refine Scoped.cons (g.observed (d := 564) (by rw [size os];decide) (by decide) noAccess) ?_
    exact Scoped.empty

  let u := opf9400a69 s
  have read := site140 e h.pc (h.pc.frame.read e _ _ (by rw [h.carry.connection]; exact w.scope))
  have p : At a u 564 := by
    refine ⟨?_,h.pc.live,h.pc.frame⟩
    change s.pc+4 = _
    rw [h.pc.pc,BitVec.add_assoc];rfl
  have val : reg u 9 = BitVec.ofNat 64 x.server.toNat := by
    change s.mem.read64 (reg s 19+16) = _
    rw [h.carry.connection,read_word _ _ w.fit,w.value]
  have carry : Carry a u := by
    apply h.carry.next (t := u) rfl
    intro j hj lt
    change (s.regs.write 9 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 9 by bv_omega)]
  have steps : Runs a (roleLog a.b) s (opb4000149 u) := by
    rw [roleLog,← h.carry.connection]
    exact read.append (site141 e p)
  refine ⟨_,steps,scope,?_⟩
  cases role : x.server
  · have jump : u.pc+40 = a.b.entry + BitVec.ofNat 64 604 := by
      rw [p.pc,BitVec.add_assoc];rfl
    rw [opb4000149,val,role]
    simp only [Bool.toNat_false,BitVec.ofNat_eq_ofNat,beq_self_eq_true,if_true]
    exact ⟨⟨jump,p.live,p.frame⟩,h.data,carry.next rfl (fun _ _ _ => rfl),h.dst,h.sp⟩
  · have fall : u.pc+4 = a.b.entry + BitVec.ofNat 64 568 := by
      rw [p.pc,BitVec.add_assoc];rfl
    rw [opb4000149,val,role]
    simp only [Bool.toNat_true,BitVec.ofNat_eq_ofNat,show ((1#64 == 0#64) = true) = False by decide,if_false]
    exact ⟨⟨fall,p.live,p.frame⟩,h.data,carry.next rfl (fun _ _ _ => rfl),h.dst,h.sp⟩

end Quic.TPWrite.ARM64
