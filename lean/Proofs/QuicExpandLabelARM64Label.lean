import Proofs.QuicExpandLabelARM64Format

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

def labelLen (s : State) := (reg s 2).toNat
def ctxLen (s : State) := (reg s 4).toNat
def total (s : State) := 10 + labelLen s + ctxLen s

theorem Entry.labels (e : Entry os base s) : labelLen s ≤ 32 := e.buffers.labelLen
theorem Entry.contexts (e : Entry os base s) : ctxLen s ≤ 32 := e.buffers.contextLen

theorem Moved.same (e : Entry os base s) (h : Moved s t u src (spot s k) n)
    (pos : k ≤ 1392) (hi : i+j ≤ k) :
    Same s t.mem u.mem i j := by
  intro p hp
  rw [within,e.stack.index (by omega)] at hp
  apply h.cells
  · rw [within,e.stack.index (by omega)];omega
  · rw [within,e.stack.index (by decide)];omega

def labelBytes (s : State) :=
  tlsPrefix s ++ collect s.mem.read8 (reg s 1) (labelLen s)

def labelLog (base : Address) (s : State) :=
  Segment.body (initLog base s ++ (secretLog base s ++ formatLog base s)) ::
    routeLog base s (reg s 1) (spot s 921) 42 (labelLen s)

theorem labelPath (e : Entry os base s) :
    ∃ u, Outer (win os) base s (labelLog base s) u ∧ At base s u 256 ∧
      Local s u.mem ∧ ArgsSaved s u ∧ Secret s u.mem ∧
      collect u.mem.read8 (spot s 912) (9+labelLen s) = labelBytes s ∧
      reg u 26 = spot s 912 ∧ reg u 0 = spot s (921+labelLen s) := by
  obtain ⟨v,p,h,f,args,header⟩ := init e
  obtain ⟨w,q,h',f',args',keyBytes⟩ := secretPath e h f args header
  obtain ⟨t,r,site,fixed,kept,key,bytes,ptr,dest,source,len⟩ := formatPath e h' f' args' keyBytes
  have bound := e.labels
  obtain ⟨g,sr,dr⟩ := inputTransfer (src:=reg s 1) (n:=labelLen s) (k:=921)
    e e.buffers.label e.labelRead bound (by omega)
  have count : reg t 2 = BitVec.ofNat 64 (labelLen s) := by rw [labelLen,BitVec.ofNat_toNat];exact len
  obtain ⟨u,run,out,last,d⟩ := route (pc:=42) e (.inl rfl) g sr dr site dest source count
  have same : Same s t.mem u.mem 832 56 := d.same e (by decide) (by decide)
  have first : Same s t.mem u.mem 912 9 := d.same e (by decide) (by decide)
  refine ⟨u,.cons (.body (p.trans (q.trans r))) run,out,d.localState e out.fixed fixed (by omega),
    kept.trans d.saved,key.keep e same,?_,d.saved.r26.trans ptr,last.trans (plus _ _ _)⟩
  rw [collect_split,first.bytes e (by decide) (by decide) (by decide),bytes,
    show atByte (spot s 912) 9 = spot s 921 from plus (bottom s) 912 9,
    d.contents e fixed e.buffers.label]
  rfl

def markLog (base : Address) (s : State) : List Event :=
  [⟨base+256,4,[(.write,spot s (921+labelLen s),1)]⟩,plain base 65,plain base 66]

theorem markPath (e : Entry os base s) (h : At base s t 256) (f : Local s t.mem)
    (args : ArgsSaved s t) (last : reg t 0 = spot s (921+labelLen s)) :
    ∃ u, Path (win os) base t (markLog base s) u ∧ At base s u 268 ∧
      Local s u.mem ∧ Held t u ∧ Changed s (921+labelLen s) 1 t.mem u.mem ∧
      collect u.mem.read8 (spot s (921+labelLen s)) 1 = [UInt8.ofNat (ctxLen s)] ∧
      reg u 0 = spot s (922+labelLen s) ∧ reg u 1 = reg s 3 ∧ reg u 2 = BitVec.ofNat 64 (ctxLen s) := by
  have bound := e.labels
  have grant : t.mem.canWrite (reg t 0) 1 = true := by rw [last];exact f.permit e (by omega)
  have p := one (s:=t) (k:=64) (f.code e) (by decide) h.pc h.live (dec64 (win os)) (op64_eq _ _ grant)
  let v := op64 t
  have mem : v.mem = t.mem.write8 (spot s (921+labelLen s)) ((reg s 4).setWidth 8) := by
    rw [← last,← args.contextLen];rfl
  have d : Changed s (921+labelLen s) 1 t.mem v.mem := by rw [mem];exact storedByte _ _ _ _
  have fixed := f.next e d (by omega) (by omega) (by omega)
  have pc65 : v.pc = base+260 := by change t.pc+4 = _;rw [h.pc,atByte,BitVec.add_assoc];rfl
  have q := one (s:=v) (k:=65) (fixed.code e) (by decide) pc65 h.live (dec65 (win os)) (op65_eq _ _)
  let w := op65 v
  have pc66 : w.pc = base+264 := by change v.pc+4 = _;rw [pc65,BitVec.add_assoc];rfl
  have r := one (s:=w) (k:=66) (fixed.code e) (by decide) pc66 h.live (dec66 (win os)) (op66_eq _ _)
  refine ⟨op66 w,?_,⟨?_,h.live,h.sp,fixed.stable⟩,fixed,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,d,?_,?_,args.context,?_⟩
  · unfold markLog
    rw [← last]
    exact p.trans (q.trans r)
  · change w.pc+4 = _
    rw [pc66,BitVec.add_assoc];rfl
  · change collect v.mem.read8 _ _ = _
    rw [mem,oneByte,byteValue];rfl
  · change reg t 0+1 = _
    rw [last,show 922+labelLen s = 921+labelLen s+1 by omega]
    exact plus _ _ 1
  · rw [ctxLen,BitVec.ofNat_toNat];exact args.contextLen

end Quic.ExpandLabel.ARM64
