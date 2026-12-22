import Proofs.QuicPeerIDOkX86Enter
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

open Crypto.X86_64

def events (pc : Val) (s : Cpu) := callEvents pc s (message s)

theorem sameEvents {s' u' : Cpu} (h : Entered win base s u) (g : Entered win base s' u')
    (pub : Public s s') :
    events (shaPC win base) u = events (shaPC win base) u' := by
  refine same_call_events ⟨?_,?_,?_,h.ret.trans g.ret.symm,rfl,h.size.trans (pub.2.2.2.1.trans g.size.symm)⟩
  · change u.regs.rdi = u'.regs.rdi
    rw [h.arg,g.arg,buf,buf,pub.1]
  · change u.regs.rsi = u'.regs.rsi
    rw [h.dst,g.dst,digestPtr,digestPtr,pub.1]
  · change u.regs.rsp = u'.regs.rsp
    rw [h.sp,g.sp,pub.1]

theorem resumed (e : Entry win base s) (h : Entered win base s t)
    (result : ShaReturn t u) (df : u.flags.df = t.flags.df) (long : ¬ size s ≤ 42) :
    ∃ w, Path base u [⟨base+286,6,[]⟩] w ∧ Prepared base s w := by
  have lo := e.stackLower
  have nv := result.2.2.2.2.1
  simp only [nonvolatile,Prod.mk.injEq] at nv
  have frame := result.2.2.2.2.2.2
  rw [h.dst,h.spNat e,show (digestPtr s).toNat = s.regs.rsp.toNat-152 from slotNat e (n:=19) (by decide)] at frame
  have stable : Stable s u.mem := by
    intro p hp
    refine Eq.trans ?_ (h.stable p hp)
    unfold scratchFree outside at hp
    apply frame <;> unfold outside <;> omega
  have tag (i : Nat) (hi : i < 192) : u.mem.read (loc s i) = t.mem.read (loc s i) := by
    have val := locNat e (i:=i) (by omega)
    apply frame <;> unfold outside <;> omega
  have pc := result.1.trans h.ret
  have path := single286 (stable.code e) pc result.2.2.1
  refine ⟨_,path,?_,result.2.2.1,df.trans h.df,?_,nv.2.1.trans h.bp,?_,stable,?_⟩
  · change u.rip+6#64 = _
    rw [pc,BitVec.add_assoc];rfl
  · change u.regs.rsp = _
    rw [result.2.1,h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · rw [idSize,if_neg long];rfl
  · change agrees s u.mem
    have first : u.mem.read (idPtr s) = 18 := (tag 190 (by decide)).trans h.tag.1
    have second := (tag 191 (by decide)).trans h.tag.2
    have length : (collect s.mem.read (host s) (size s)).length = size s := by simp [collect]
    have out := result.2.2.2.2.2.1
    unfold digest at out
    rw [h.arg,h.dst,h.headers.2.2,show (BitVec.ofNat 64 (size s)).toNat = size s from
      Nat.mod_eq_of_lt (BitVec.isLt _)] at out
    rw [agrees,idSize,if_neg long,show 34 = 32+2 from rfl,prefixed,peerID,length,if_neg long,
      first,idNext,second,idBody,← localDigest,← h.data]
    exact congrArg (fun xs => (18 : UInt8) :: 32 :: xs) out

theorem middle (e : Entry win base s) (h : Entered win base s t) (long : ¬ size s ≤ 42) :
    let pc := shaPC win base
    ∃ u, ObservedExecution pc t (events pc t) u ∧
      returnAt pc (events pc t).length t = some u ∧
      (events pc t).length = Native.steps (size s) ∧
      ∃ w, Path base u [⟨base+286,6,[]⟩] w ∧ Prepared base s w := by
  obtain ⟨u,ret,result,run⟩ := sha256_observed _ _ _ _ (setup e h)
  have lo := e.stackLower
  obtain ⟨_,exec,_⟩ := returnAt_execution ret
  refine ⟨u,run,?_,?_,resumed e h (post (setup e h) (by rw [h.spNat e];omega) result run)
    (congrArg (fun p => p.2.2.2.2.2) exec.platform) long⟩
  · unfold events
    rw [callEvents_length]
    exact ret
  · unfold events
    rw [callEvents_length,h.size]
    unfold callSteps bodySteps optionalMove Native.steps
    split <;> omega

#print axioms middle
end Quic.PeerIDOk.X86_64
