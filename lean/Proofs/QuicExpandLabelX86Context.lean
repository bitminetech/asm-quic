import Proofs.QuicExpandLabelX86Label

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

def parameters (s : Cpu) := Quic.ExpandLabel.input (pointers s) s.mem.read

theorem encoded (s : Cpu) : encode (parameters s) =
    labelBytes s ++ [UInt8.ofNat (ctxLen s)] ++ collect s.mem.read s.regs.rcx (ctxLen s) := by
  simp only [encode,parameters,Quic.ExpandLabel.input,collect_size];rfl

theorem size (s : Cpu) : (encode (parameters s)).length = total s := by
  rw [encodedLength]
  simp only [parameters,Quic.ExpandLabel.input,collect_size];rfl

def contextLog (base : Val) (s : Cpu) : List Segment :=
  labelLog base s ++ (.body (markLog base s) ::
    selectLog250 base s s.regs.rcx (spot s (986+labelLen s)) (ctxLen s))

structure Payload (s : Cpu) (m : Mem) : Prop where
  contents : Contents s m
  info : collect m.read (spot s 976) (total s) = encode (parameters s)

theorem contextPath (e : Entry os base s) :
    ∃ u, Outer base s (contextLog base s) u ∧ At base s u 320 ∧
      Payload s u.mem ∧ u.regs.rax = atByte (spot s 976) (total s) := by
  obtain ⟨t,p,atMark,key,ctx,bytes,last⟩ := labelPath e
  obtain ⟨v,q,arm,delta,mark⟩ := markPath e atMark key ctx last
  have l := e.labels
  have c := e.contexts
  have g := inbound (src:=s.regs.rcx) (n:=ctxLen s) (k:=986+labelLen s)
    e e.buffers.context (by omega) (by omega) (by omega)
  obtain ⟨u,r,d⟩ := select250 e arm g
  have same : Same s t.mem u.mem 864 88 := (sameDelta e delta (by omega) (by decide) (by omega)).trans
    (d.same e (by omega) (by decide) (by omega))
  have first : Same s t.mem u.mem 976 (9+labelLen s) :=
    (sameDelta e delta (by omega) (by decide) (by omega)).trans (d.same e (by omega) (by decide) (by omega))
  have mid : Same s v.mem u.mem (985+labelLen s) 1 := d.same e (by omega) (by omega) (by omega)
  have fv := arm.atSite.fixed
  refine ⟨u,p.trans (.cons (.body q) r),d.atEnd e fv (by omega),⟨key.keep e same,?_⟩,?_⟩
  · have pre : collect u.mem.read (spot s 976) (9+labelLen s) = labelBytes s :=
      (first.bytes e (by omega) (by omega) (by omega)).trans bytes
    have byte : collect u.mem.read (spot s (985+labelLen s)) 1 = [UInt8.ofNat (ctxLen s)] :=
      (mid.bytes e (by omega) (by omega) (by omega)).trans mark
    rw [encoded,total,collect_split,show 10+labelLen s = 9+labelLen s+1 by omega,
      collect_split u.mem.read _ (9+labelLen s) 1,pre,plus,plus,
      show 976+(9+labelLen s) = 985+labelLen s by omega,
      show 976+(9+labelLen s+1) = 986+labelLen s by omega]
    have tail := d.contents e fv e.buffers.context
    unfold spot at byte tail
    rw [byte,tail]
  · rw [d.endPtr,plus,plus,total,show 986+labelLen s+ctxLen s = 976+(10+labelLen s+ctxLen s) by omega]

#print axioms contextPath
end Quic.ExpandLabel.X86_64
