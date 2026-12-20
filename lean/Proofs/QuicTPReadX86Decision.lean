import Proofs.QuicTPReadX86FinalID

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


def CheckedAt (a : Invocation os) (s : Cpu) : Option Pending → Prop
  | none => AtError a s
  | some q => LoopAt a s 1365 a.b.stop [] q

theorem checkedAtEnd (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 108 a.b.stop [] q)
    {server retry : Bool} (role : (peerContext a).server = server) (flag : (peerContext a).retried = retry) :
    ∃ t, Route engine os.profile a.b c ((requiredLog os.profile a.b q.seen server retry).map Observation.step) s t ∧
      CheckedAt a t (checked (peerContext a) (some q)) := by
  obtain ⟨u,path,done⟩ := required e c h role flag
  subst server retry
  refine ⟨u,path,?_⟩
  change LoopAt a u (if complete (peerContext a) q then 1365 else 1441) _ _ _ at done
  change CheckedAt a u (if complete (peerContext a) q then some q else none)
  split at done <;> simp only [*,if_true,if_false]
  · exact done
  · exact ⟨_,_,_,done⟩

variable {q' : Pending} {y : Wire} {d : Invocation os} {k : Load os.profile}

theorem parseLoop (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (cp : CopyGrant a) (cp' : CopyGrant d) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d) wire y)
    (start : erase q = erase q')
    (left : LoopAt a s 108 cur wire q) (right : LoopAt d t 108 cur y q') :
    ∃ log : List (Observation Trace), ∃ u u',
      Route engine os.profile a.b (readerChildren a) log s u ∧
      Route engine os.profile d.b (readerChildren d) log t u' ∧
      CheckedAt a u (parse (peerContext a) (wire.length / 2) q wire) ∧
      CheckedAt d u' (parse (peerContext d) (y.length / 2) q' y) ∧
      cost charge log ≤ 240 * wire.length + 304 := by
  obtain ⟨result,scan⟩ := Scan.total (peerContext a) q wire
  obtain ⟨log,u,u',out,p,r,step,other,next,same,limit⟩ :=
    scanLoop e f z w g g' cp cp' layout ctx scan pub start left right
  rw [scan.reference,next.reference]
  have bound : cost charge log ≤ 240 * wire.length + 288 := limit
  cases result <;> cases out <;> simp only [Option.map_some,Option.map_none,Option.some.injEq,reduceCtorEq] at same
  · exact ⟨log,u,u',p,r,step,other,by omega⟩
  · rename_i x x'
    have seen : x.seen = x'.seen := by have eq := congrArg Pending.seen same;exact eq
    obtain ⟨v,p₁,end₁⟩ := checkedAtEnd (q := x) e (readerChildren a) step ctx.server ctx.retried
    obtain ⟨v',p₂,end₂⟩ := checkedAtEnd (q := x') f (readerChildren d) other rfl rfl
    have logs : requiredLog os.profile a.b x.seen (peerContext d).server (peerContext d).retried =
        requiredLog os.profile d.b x'.seen (peerContext d).server (peerContext d).retried := by rw [layout,seen]
    rw [logs] at p₁
    refine ⟨_,_,_,p.append p₁,r.append p₂,end₁,end₂,?_⟩
    erw [costAppend,costSteps]
    have := requiredBound os.profile d.b x'.seen (peerContext d).server (peerContext d).retried
    omega

end Quic.TPRead.X86_64
