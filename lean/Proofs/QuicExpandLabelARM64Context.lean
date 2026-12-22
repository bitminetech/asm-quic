import Proofs.QuicExpandLabelARM64Label

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

def parameters (s : State) := Quic.ExpandLabel.input (pointers s) s.mem.read8

theorem encoded (s : State) : encode (parameters s) =
    labelBytes s ++ [UInt8.ofNat (ctxLen s)] ++ collect s.mem.read8 (reg s 3) (ctxLen s) := by
  simp only [encode,parameters,Quic.ExpandLabel.input,collect_size];rfl

theorem size (s : State) : (encode (parameters s)).length = total s := by
  rw [encodedLength]
  simp only [parameters,Quic.ExpandLabel.input,collect_size];rfl

def contextLog (base : Address) (s : State) : List Segment :=
  labelLog base s ++ (.body (markLog base s) ::
    routeLog base s (reg s 3) (spot s (922+labelLen s)) 67 (ctxLen s))

structure Payload (s : State) (m : Memory) : Prop where
  secret : Secret s m
  info : collect m.read8 (spot s 912) (total s) = encode (parameters s)

theorem contextPath (e : Entry os base s) :
    ∃ u, Outer (win os) base s (contextLog base s) u ∧ At base s u 356 ∧
      Local s u.mem ∧ ArgsSaved s u ∧ Payload s u.mem ∧
      reg u 26 = spot s 912 ∧ reg u 0 = atByte (spot s 912) (total s) := by
  obtain ⟨t,p,atMark,ft,args,key,bytes,ptr,last⟩ := labelPath e
  obtain ⟨v,q,site,fv,saved,delta,mark,dest,src,len⟩ := markPath e atMark ft args last
  have l := e.labels
  have c := e.contexts
  obtain ⟨g,sr,dr⟩ := inputTransfer (src:=reg s 3) (n:=ctxLen s) (k:=922+labelLen s)
    e e.buffers.context e.contextRead c (by omega)
  obtain ⟨u,r,out,stop,d⟩ := route (pc:=67) e (.inr (.inl rfl)) g sr dr site dest src len
  have same : Same s t.mem u.mem 832 56 := (delta.same e (by omega) (by decide) (by omega)).trans
      (d.same e (by omega) (by omega))
  have first : Same s t.mem u.mem 912 (9+labelLen s) :=
    (delta.same e (by omega) (by decide) (by omega)).trans (d.same e (by omega) (by omega))
  have mid : Same s v.mem u.mem (921+labelLen s) 1 := d.same e (by omega) (by omega)
  have regs := saved.trans d.saved
  refine ⟨u,p.trans (.cons (.body q) r),out,d.localState e out.fixed fv (by omega),
    args.trans regs,⟨key.keep e same,?_⟩,regs.r26.trans ptr,?_⟩
  · have pre : collect u.mem.read8 (spot s 912) (9+labelLen s) = labelBytes s :=
      (first.bytes e (by omega) (by omega) (by omega)).trans bytes
    have byte : collect u.mem.read8 (spot s (921+labelLen s)) 1 = [UInt8.ofNat (ctxLen s)] :=
      (mid.bytes e (by omega) (by omega) (by omega)).trans mark
    rw [encoded,total,collect_split,show 10+labelLen s = 9+labelLen s+1 by omega,
      collect_split u.mem.read8 _ (9+labelLen s) 1,pre,plus,plus,
      show 912+(9+labelLen s) = 921+labelLen s by omega,
      show 912+(9+labelLen s+1) = 922+labelLen s by omega]
    have tail := d.contents e fv e.buffers.context
    unfold spot at byte tail
    rw [byte,tail]
  · rw [stop,plus,plus,total,show 922+labelLen s+ctxLen s = 912+(10+labelLen s+ctxLen s) by omega]

#print axioms contextPath
end Quic.ExpandLabel.ARM64
