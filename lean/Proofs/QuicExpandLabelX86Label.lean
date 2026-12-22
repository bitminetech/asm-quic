import Proofs.QuicExpandLabelX86Format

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

theorem Moved.same (e : Entry os base s) (h : Moved base s t u src (spot s k) n pc)
    (pos : k ≤ 1360) (lo : 864 ≤ i) (hi : i+j ≤ k) :
    Same s t.mem u.mem i j := by
  intro p hp
  apply h.frame
  · exact localFree e hp lo (by omega)
  · rw [within,e.area.stack.index (by omega)]
    rw [within,e.area.stack.index (by omega)] at hp
    omega

theorem Moved.contents (e : Entry os base s) (h : Moved base s t u src dst n pc)
    (f : Fixed s t.mem) (r : Span (bottom s) 1440 src n) :
    collect u.mem.read dst n = collect s.mem.read src n :=
  collect_eq fun i hi => (h.data i hi).trans (f.source e r hi)

def labelBytes (s : Cpu) :=
  tlsPrefix s ++ collect s.mem.read s.regs.rsi (labelLen s)

def labelLog (base : Val) (s : Cpu) :=
  Segment.body (initLog base s ++ (secretLog base s ++ formatLog base s)) ::
    selectLog163 base s s.regs.rsi (spot s 985) (labelLen s)

theorem labelPath (e : Entry os base s) :
    ∃ u, Outer base s (labelLog base s) u ∧ At base s u 233 ∧
      Contents s u.mem ∧ u.regs.r13 = s.regs.rcx ∧
      collect u.mem.read (spot s 976) (9+labelLen s) = labelBytes s ∧
      u.regs.rax = spot s (985+labelLen s) := by
  obtain ⟨v,p,h⟩ := initializeStack e
  obtain ⟨w,q,h'⟩ := stageSecret e h
  obtain ⟨t,r,arm,key,ctx,bytes⟩ := formatPath e h'
  have bound := e.labels
  have g := inbound (k:=985) (src:=s.regs.rsi) (n:=labelLen s) e e.buffers.label
    (by omega) (by decide) (by omega)
  obtain ⟨u,run,d⟩ := select163 e arm g
  have fixed := arm.atSite.fixed
  have same : Same s t.mem u.mem 864 88 := d.same e (by decide) (by decide) (by decide)
  have first : Same s t.mem u.mem 976 9 := d.same e (by decide) (by decide) (by decide)
  refine ⟨u,.cons (.body (p.trans (q.trans r))) run,d.atEnd e fixed (by omega),
    key.keep e same,d.after.context.trans ctx,?_,d.endPtr.trans (plus _ _ _)⟩
  rw [collect_split,first.bytes e (by decide) (by decide) (by decide),bytes,
    show atByte (spot s 976) 9 = spot s 985 from plus (bottom s) 976 9,
    d.contents e fixed e.buffers.label]
  rfl

def markLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+233,4,[(.read,spot s 864,8)]⟩,⟨base+237,2,[(.write,spot s (985+labelLen s),1)]⟩,
   ⟨base+239,4,[]⟩,⟨base+243,3,[]⟩,⟨base+246,4,[(.read,spot s 864,8)]⟩]

theorem markPath (e : Entry os base s) (h : At base s t 233) (key : Contents s t.mem)
    (ctx : t.regs.r13 = s.regs.rcx) (last : t.regs.rax = spot s (985+labelLen s)) :
    ∃ u, Path base t (markLog base s) u ∧
      Armed base s u s.regs.rcx (spot s (986+labelLen s)) (ctxLen s) 250 ∧
      Delta (bottom s) (985+labelLen s) 1 t.mem.read u.mem.read ∧
      collect u.mem.read (spot s (985+labelLen s)) 1 = [UInt8.ofNat (ctxLen s)] := by
  have b := e.labels
  have pc : t.rip = base+233 := h.pc
  have p := single233 (s:=t) (h.fixed.code e) pc h.live
  rw [h.sp] at p
  let a := op233 t
  have pcA : a.rip = base+237 := by change t.rip+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := single237 (s:=a) (h.fixed.code e) pcA h.live
  have endA : a.regs.rax = spot s (985+labelLen s) := last
  rw [endA] at q
  let v := op237 a
  have len : a.regs.rcx = s.regs.r8 := by
    change t.mem.readSize .q t.regs.rsp = _
    rw [h.sp,key.fields.size]
  have write : v.mem = t.mem.writeSize .b (spot s (985+labelLen s)) s.regs.r8 := by
    unfold v op237
    dsimp only
    rw [endA]
    exact maskedLow _ _ _ len
  have delta : Delta (bottom s) (985+labelLen s) 1 t.mem.read v.mem.read := by
    rw [write];exact storedByte _ _ _ _
  have fixed := h.fixed.next e delta (by omega)
  have pcV : v.rip = base+239 := by change a.rip+2 = _;rw [pcA,BitVec.add_assoc];rfl
  have r := single239 (s:=v) (fixed.code e) pcV h.live
  let w := op239 v
  have pcW : w.rip = base+243 := by change v.rip+4 = _;rw [pcV,BitVec.add_assoc];rfl
  have z := single243 (s:=w) (fixed.code e) pcW h.live
  let x := op243 w
  have pcX : x.rip = base+246 := by change w.rip+3 = _;rw [pcW,BitVec.add_assoc];rfl
  have y := single246 (s:=x) (fixed.code e) pcX h.live
  have sp : x.regs.rsp = spot s 864 := h.sp
  rw [sp] at y
  have stop : (op246 x).rip = base+250 := by change x.rip+4 = _;rw [pcX,BitVec.add_assoc];rfl
  refine ⟨_,p.trans (q.trans (r.trans (z.trans y))),
    ⟨⟨stop,h.live,h.df,h.sp,fixed⟩,?_,ctx,?_⟩,delta,?_⟩
  · change t.regs.rax+1 = _
    rw [last,show spot s (985+labelLen s)+1 = spot s (985+labelLen s+1) from plus _ _ 1,
      show 985+labelLen s+1 = 986+labelLen s by omega]
  · change v.mem.readSize .q x.regs.rsp = _
    rw [sp,wordKept e delta (by omega) (by decide) (by omega),key.fields.size,ctxLen,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · change collect v.mem.read _ _ = _
    rw [write,oneByte,byteValue];rfl

end Quic.ExpandLabel.X86_64
