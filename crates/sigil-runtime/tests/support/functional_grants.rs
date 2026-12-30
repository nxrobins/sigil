// Shared by the in-process and independently signed Public pilot tests.
use super::{
    CapGrant, FsGrant, FsWriteGrant, IoGrants, KvGrant, KvWriteGrant, NetGrant, RandomGrant,
    SecretGrant, TimeGrant, Z3Grant,
};

pub(super) fn grant_cases() -> [(&'static str, IoGrants); 15] {
    let empty = IoGrants::none();
    let value = |value| SecretGrant {
        name: "token".into(),
        value,
    };
    let root = || std::path::PathBuf::from(".");

    [
        (
            "grant0",
            IoGrants {
                net: vec![NetGrant {
                    host_pattern: "localhost".into(),
                    methods: vec![],
                }],
                ..empty.clone()
            },
        ),
        (
            "grant1",
            IoGrants {
                fs: vec![FsGrant { root: root() }],
                ..empty.clone()
            },
        ),
        (
            "grant2",
            IoGrants {
                fs_write: vec![FsWriteGrant { root: root() }],
                ..empty.clone()
            },
        ),
        (
            "grant3",
            IoGrants {
                kv: vec![KvGrant {
                    root: root(),
                    namespace: "a".into(),
                }],
                ..empty.clone()
            },
        ),
        (
            "grant4",
            IoGrants {
                kv_write: vec![KvWriteGrant {
                    root: root(),
                    namespace: "a".into(),
                }],
                ..empty.clone()
            },
        ),
        (
            "grant5",
            IoGrants {
                time: vec![TimeGrant::Frozen(1)],
                ..empty.clone()
            },
        ),
        (
            "grant6",
            IoGrants {
                random: vec![RandomGrant::Seeded(1)],
                ..empty.clone()
            },
        ),
        (
            "grant7",
            IoGrants {
                z3: vec![Z3Grant::Solve],
                ..empty.clone()
            },
        ),
        (
            "grant8",
            IoGrants {
                secret: vec![value(vec![1])],
                ..empty.clone()
            },
        ),
        (
            "grant9",
            IoGrants {
                caps: vec![CapGrant {
                    type_name: "File".into(),
                }],
                ..empty.clone()
            },
        ),
        (
            "zeroSeed",
            IoGrants {
                random: vec![RandomGrant::Seeded(0)],
                ..empty.clone()
            },
        ),
        (
            "otherValue",
            IoGrants {
                secret: vec![value(vec![2, 3, 4])],
                ..empty.clone()
            },
        ),
        (
            "atCap",
            IoGrants {
                time: vec![TimeGrant::Frozen(7); 256],
                ..empty.clone()
            },
        ),
        (
            "aboveCap",
            IoGrants {
                time: vec![TimeGrant::Frozen(7); 257],
                ..empty.clone()
            },
        ),
        (
            "combined",
            IoGrants {
                random: vec![RandomGrant::Seeded(0)],
                secret: vec![value(vec![1, 2])],
                ..empty.clone()
            },
        ),
    ]
}
