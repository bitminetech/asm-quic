import Proofs.QuicCertExtsX86Octets

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open EthLib.Serialization

variable {d : Target} {i tag first last : Nat} {critical : Bool}

def afterLog (b : Buffers) (os : OS) (base : Nat) (x : Input) (p : Nat) :=
  let pre := (noncriticalLog b).map Observation.step ++ readLog b os .field base x p
  match next x p with
  | none => pre
  | some h =>
    let tag := pre ++ (fieldTagLog b).map Observation.step
    if h.tag = 1 then tag ++ explicitLog b os base x h
    else tag ++ (payloadLog b h).map Observation.step

theorem afterBound (b : Buffers) (os : OS) (base : Nat) (x : Input) (p : Nat) :
    cost (afterLog b os base x p) ≤ 137 := by
  have flagSize : (noncriticalLog b).length = 1 := rfl
  have tagSize : (fieldTagLog b).length = 2 := rfl
  have read := readBound b os .field base x p
  unfold afterLog
  dsimp only
  split
  · rw [cost_append,cost_steps];omega
  · next h _ =>
      have expl := explicitBound b os base x h
      have body := payloadBound b h
      split <;> simp only [cost_append,cost_steps] <;> omega

theorem afterRead (e : Loaded load a) (o : Der.Value) (valid : oidOK o = true)
    {base p : Nat} {x : Input} (c : Lookup a s 470 d)
    (w : Window a.b (original a) base x) (stop : base+x.size = d.stop)
    (cursor : d.pos+d.width = base+p) (small : x.size ≤ 2048) (fit : p ≤ x.size) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (afterLog a.b os base x p) s t ∧
      Decoded a s t d (afterOID o x p) := by
  obtain ⟨v,start,work,ready⟩ := noncritical e c
  rw [cursor] at ready
  obtain ⟨u,run,change,res⟩ := fieldRead e .field (.inl rfl) ready w stop fit
  have pre := Route.append (.block start (noncriticalScope e)) run
  unfold afterLog afterOID
  rw [if_pos valid]
  dsimp only
  cases pick : next x p with
  | none =>
    rw [pick] at res
    exact ⟨u,pre,res⟩
  | some h =>
    rw [pick,FieldResult] at res
    obtain ⟨q,test,r,kept,eq,vals⟩ := fieldTag e res.1.ready res.2 (h.tag ≠ 1) (tagNe _ 1)
    have head := pre.append (.block test (fieldTagScope e))
    have delta : Work os.profile a.b (bytes s.mem) (bytes q.mem) := by
      rw [eq];exact ChangedWithin.chain work (change h pick)
    have saved := res.1.unchanged e kept r eq
    simp only [Option.bind_some]
    by_cases explicit : h.tag = 1
    · rw [if_pos explicit,if_pos explicit]
      rw [if_neg (fun ne => ne explicit)] at saved
      obtain ⟨t,path,out⟩ := explicitRead e o saved vals w stop small pick explicit
      exact ⟨t,head.append path,out.before delta⟩
    · rw [if_neg explicit,if_neg explicit]
      rw [if_pos explicit] at saved
      obtain ⟨t,path,scope,out⟩ := payload e saved vals w stop small pick o
      exact ⟨t,head.append (.block path scope),out.before delta⟩

end Quic.CertExts.X86_64
