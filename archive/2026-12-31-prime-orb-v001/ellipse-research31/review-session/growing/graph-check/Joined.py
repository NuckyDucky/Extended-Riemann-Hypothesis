"""Replay Check.py plus the independently bound continuation and all-radii snapshots."""
import Check as c
c.expected = {k:c.prefix+n for k,n in {
    'circle-unique':'continuation_two_circles',
    'circle-joined':'meromorphic_recovery',
    'circle-sequence':'meromorphic_sequence',
    'circle-unified':'unified_recovery',
    'circle-local':'H_local',
}.items() if (c.matrix/(k+'-audit.json')).is_file()}
assert {'circle-unique','circle-joined','circle-sequence'}<=c.expected.keys()
groups=c.collect()
for digest,rows in groups.items():
    c.group(digest,rows)
print("PASS",len(c.expected),"further continuation checks")
