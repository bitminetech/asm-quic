import Proofs.QuicTPReadARM64CommitSites

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



def txLoadLog (b : Buffers) : List Event :=
  [⟨b.entry+1176,4,[(.read,fieldAddr b 2056,8)]⟩,⟨b.entry+1180,4,[(.read,fieldAddr b 2112,8)]⟩]

theorem txLoad (e : Loaded l a) (c : Children Arm64.State)
    (h : CommitAt a s 1176) (mem : BeforeTx a.b (bytes a.initial.mem) (bytes s.mem) q) :
    ∃ t, Route engine os.profile a.b c ((txLoadLog a.b).map Observation.step) s t ∧
      CommitAt a t 1184 ∧ t.mem = s.mem ∧
      reg t 9 = BitVec.ofNat 64 q.limits.maxData ∧
      reg t 10 = BitVec.ofNat 64 (priorMax a.b (bytes a.initial.mem)) := by
  have g := e.geometry
  have lo : reads os.profile a.b (fieldAddr a.b 2056) 8 := .inl (g.connectionRead (by decide))
  have hi : reads os.profile a.b (fieldAddr a.b 2112) 8 := .inl (g.connectionRead (by decide))
  have a0 : reg s 19 + 2056 = fieldAddr a.b 2056 := congrArg (· + 2056) h.conn
  have r0 := commitOpStep6 e h.frame h.live h.pc (by rw [a0];exact Framed.read e h.frame _ _ lo)
  let u := commitOp6 s
  have p1 : u.pc = a.b.entry + 1180 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have a1 : reg u 19 + 2112 = fieldAddr a.b 2112 := congrArg (· + 2112) h.conn
  have r1 := commitOpStep7 (s := u) e h.frame h.live p1 (by rw [a1];exact Framed.read e h.frame _ _ hi)
  let t := commitOp7 u
  have p2 : t.pc = a.b.entry + 1184 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have log : [observe a.b.entry 294 s,observe a.b.entry 295 u] = txLoadLog a.b := by
    change ([⟨a.b.entry+1176,4,[(.read,reg s 19+2056,8)]⟩,
      ⟨a.b.entry+1180,4,[(.read,reg u 19+2112,8)]⟩] : List Event) = _
    rw [a0,a1];rfl
  have path : Path engine os.profile a.b (txLoadLog a.b) s t := by rw [← log];exact r0.append r1
  have scope : Scoped os.profile a.b (txLoadLog a.b) :=
    .cons (g.observed (d := 1176) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,fieldAddr a.b 2056,8)) lo))
      (.cons (g.observed (d := 1180) (by rw [size os];decide) (by decide)
        (singleAccess (x := (.read,fieldAddr a.b 2112,8)) hi)) .empty)
  obtain ⟨peer,old⟩ := mem.operands g
  refine ⟨t,.block path scope,⟨h.frame,h.live,p2,h.sp,h.conn,h.ambient,h.bank⟩,rfl,?_,?_⟩
  · change s.mem.read64 (reg s 19 + 2056) = _
    rw [a0,fieldAddr,read_word _ _ (g.connectionFit (d := 2056) (by decide))]
    exact peer
  · change s.mem.read64 (reg u 19 + 2112) = _
    rw [a1,fieldAddr,read_word _ _ (g.connectionFit (d := 2112) (by decide))]
    exact old

end Quic.TPRead.ARM64
